{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE QuasiQuotes #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ScopedTypeVariables #-}

module ConfigSpec where

import Control.Exception (IOException, try)
import Data.Either (isLeft)
import Data.Either.Extra (mapLeft)
import Data.List (isInfixOf, isPrefixOf)
import Language.Prolog (ProgramClause, consultString)
import Prolog.Programming.CodeAnalysis.Types (
  CheckStage (..),
  CodeAnalysisConfig (..),
  InliningConfig (..),
  RedundantCodeConfig (..),
  Severity (..),
  SymbolOverloadConfig (..),
  TimeoutDivisor (TimeoutDivisor),
  WithSeverity (WithSeverity),
 )
import Prolog.Programming.Data (Config)
import Prolog.Programming.Task (checkTask, exampleConfig, toInstance, verifyConfig)
import Prolog.Programming.Types (CutOffPoint (..), codeAnalysis, cutOffChecks, taskConfig)
import Test.Hspec (Spec, describe, it, shouldReturn, shouldSatisfy)
import qualified Text.RawString.QQ as RS (r)

evaluateVerify :: Config -> IO (Either String ())
evaluateVerify config = do
  result <- try (verifyConfig config) :: IO (Either IOException ())

  pure $ mapLeft show result

withoutConfigPart :: Config
withoutConfigPart = "\n" ++ unlines (dropWhile (not . isPrefixOf "---") $ lines exampleConfig)

cutOffTaskConfig :: Config
cutOffTaskConfig =
  [RS.r|
specifications:
  - 'check([],[])'
  - 'check([1],[2])'
------------------------------
/* Define the predicate check/2, which holds when the second list is the first list with every item doubled. */
check([],[]).
------------------------------
check([],[]).
check([X|Xs],[Y|Ys]) :- Y is X * 2, check(Xs,Ys).
|]

-- a submission that fails the second specification
failingSubmission :: [ProgramClause]
failingSubmission = case consultString "check([],[])." of
  Left err -> error $ "failed to parse the failing submission: " ++ show err
  Right prog -> prog

cutOffName :: CutOffPoint -> String
cutOffName = \case
  NoCutOff -> "none"
  CutOffBeforeTests -> "before-tests"
  CutOffBeforeTestRunner -> "before-test-runner"
  CutOffBeforeAfterTests -> "before-after-tests"
  CutOffBeforeRedundantCode -> "before-redundant-code"

rejectsSubmission :: CutOffPoint -> IO Bool
rejectsSubmission cutOff = do
  let inst = toInstance $ "cutOffChecks: " ++ cutOffName cutOff ++ "\n" ++ cutOffTaskConfig
  result <-
    try (checkTask (fail . show) (\_ -> pure ()) (const $ pure ()) inst failingSubmission)
      :: IO (Either IOException ())
  pure $ isLeft result

spec :: Spec
spec = describe "ExampleConfig" $ do
  it "example config should be valid" $
    evaluateVerify exampleConfig `shouldReturn` Right ()
  it "rejects config with unknown fields" $ do
    result <-
      evaluateVerify $ "mainTesTimeout: 10000" ++ withoutConfigPart -- no-spell-check
    result `shouldSatisfy` \case
      Right () -> False
      Left msg -> "Unknown or forbidden fields: mainTesTimeout" `isInfixOf` msg -- no-spell-check
  it "rejects config with negative mainTestTimeout" $ do
    result <-
      evaluateVerify $ "mainTestTimeout: -10000" ++ withoutConfigPart
    result `shouldSatisfy` \case
      Right () -> False
      Left msg -> "mainTestTimeout must be non-negative" `isInfixOf` msg
  it "rejects code analysis configs with stage set to 'before-tests' and status unlike 'reject'" $ do
    result <-
      evaluateVerify $
        [RS.r|
codeAnalysis:
  symbolOverload:
    status: hint
    stage: before-tests
      |]
          ++ withoutConfigPart
    result `shouldSatisfy` \case
      Right () -> False
      Left msg -> "Code analysis configs using the 'before-tests' stage must use the 'reject' status" `isInfixOf` msg
  it "doesn't allow to set the stage for 'redundantCode'" $ do
    result <-
      evaluateVerify $
        [RS.r|
codeAnalysis:
  redundantCode:
    status: reject
    stage: before-tests
      |]
          ++ withoutConfigPart
    result `shouldSatisfy` \case
      Right () -> False
      Left msg -> "Unknown or forbidden fields: stage" `isInfixOf` msg
  it "parses stages correctly" $ do
    let config =
          [RS.r|
rigorousValidation: false

codeAnalysis:
  redundantCode:
    status: warn
  symbolOverload:
    status: reject
    stage: before-tests
  inlining:
    status: hint
    stage: after-tests
      |]
            ++ withoutConfigPart
    result <- evaluateVerify config

    result `shouldSatisfy` \case
      Left _ -> False
      Right () -> case codeAnalysis $ taskConfig $ toInstance config of
        CodeAnalysisConfig {
          redundantCode = RedundantCodeConfig (Just (WithSeverity Warn (TimeoutDivisor 1), AfterTests))
          , symbolOverload = SymbolOverloadConfig (Just (WithSeverity Error (), BeforeTests))
          , inlining = InliningConfig (Just (WithSeverity Hint (), AfterTests))
          } -> True
        _ -> False

  describe "cutOffChecks" $ do
    it "lets a failing submission through when the checks are cut before the test runner" $
      rejectsSubmission CutOffBeforeTestRunner `shouldReturn` False
    it "rejects a failing submission when no cut-off is set" $
      rejectsSubmission NoCutOff `shouldReturn` True
    it "parses every cut-off value the configuration documents" $ do
      let cases =
            [ (NoCutOff, "none")
            , (CutOffBeforeTests, "before-tests")
            , (CutOffBeforeTestRunner, "before-test-runner")
            , (CutOffBeforeAfterTests, "before-after-tests")
            , (CutOffBeforeRedundantCode, "before-redundant-code")
            ]
          parsed value =
            cutOffChecks $ taskConfig $ toInstance $ "cutOffChecks: " ++ value ++ "\n" ++ cutOffTaskConfig
      pure (map (parsed . snd) cases) `shouldReturn` map fst cases
    it "still rejects a failing sample solution when a cut-off is set" $ do
      let badSample =
            [RS.r|
specifications:
  - 'check([],[])'
  - 'check([1],[2])'
------------------------------
/* Define the predicate check/2, which holds when the second list is the first list with every item doubled. */
check([],[]).
------------------------------
check([],[]).
|]
      result <- evaluateVerify $ "cutOffChecks: before-test-runner\n" ++ badSample
      result `shouldSatisfy` \case
        Right () -> False
        Left msg -> "Failure during check of sample solution" `isInfixOf` msg
    it "rejects an unknown cut-off value" $ do
      result <- evaluateVerify $ "cutOffChecks: before-lunch\n" ++ cutOffTaskConfig
      result `shouldSatisfy` \case
        Left msg -> "Unknown cutOffChecks value: before-lunch" `isInfixOf` msg
        Right () -> False
