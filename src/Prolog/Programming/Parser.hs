{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE FlexibleInstances #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Prolog.Programming.Parser (
  parseInstance,
  parseSpec,
) where

import Control.Monad (unless, void, when)

import Data.List (intercalate, isPrefixOf)

import Language.Prolog (Signature (..), Term, consultString, term, terms)

import Data.Aeson (Result (..), fromJSON)
import Data.Aeson.Key (toString)
import qualified Data.Aeson.KeyMap as KM (keys)
import qualified Data.ByteString.Char8 as BS (pack)
import Data.Data (Typeable)
import Data.Foldable (toList)
import Data.Maybe (fromJust, isNothing, listToMaybe)
import qualified Data.Set as Set (empty, fromList)
import qualified Data.Text as T (Text, split, unpack)
import Data.Yaml (FromJSON (..), Object, Value (..), decodeEither', withArray, withObject, withText, (.!=), (.:?))
import Data.Yaml.Aeson (Parser)
import GHC.Generics (Rep)
import Prolog.Programming.CodeAnalysis.Config (
  emptyCodeAnalysisConfig,
 )
import Prolog.Programming.CodeAnalysis.Types (
  AdditionalMessage (..),
  CheckStage (..),
  CodeAnalysisConfig (CodeAnalysisConfig),
  CodeAnalysisRuleConfig,
  CutUsageConfig (..),
  EarlyRecursionConfig (..),
  ForbiddenPredicatesConfig (..),
  IgnoredPredicates (..),
  InconsistentAritiesConfig (..),
  InliningConfig (..),
  RecursionConfig (..),
  RedundantCodeConfig (..),
  SingletonVariablesConfig (..),
  SymbolOverloadConfig (..),
  TimeoutDivisor (..),
  UngroupedDefinitionsConfig (..),
  WithSeverity (..),
 )
import qualified Prolog.Programming.CodeAnalysis.Types as CA (Severity (..))
import Prolog.Programming.TypeHelper (FieldNames, recordFieldNames, typeName)
import Prolog.Programming.Types (
  CutOffPoint (..),
  Expection (..),
  Include (..),
  IncludeHidden,
  IncludeTask,
  Requirement (..),
  Spec (..),
  TaskConfig (..),
  TaskInstance (..),
  Timeout (..),
  TreeStyle (..),
  Visibility (..),
  Visualize (..),
 )
import Text.Parsec hiding (Error)
import qualified Text.Read as T (readMaybe)

rejectUnknownFields :: [String] -> Object -> Parser ()
rejectUnknownFields known obj =
  unless (null unknown)
    $ fail
    $ "Unknown or forbidden fields: " ++ intercalate ", " unknown
  where
    unknown = filter (`notElem` known) $ map toString $ KM.keys obj

cutOffNames :: [(T.Text, CutOffPoint)]
cutOffNames =
  [ ("none", NoCutOff)
  , ("before-tests", CutOffBeforeTests)
  , ("before-test-runner", CutOffBeforeTestRunner)
  , ("before-after-tests", CutOffBeforeAfterTests)
  , ("before-redundant-code", CutOffBeforeRedundantCode)
  ]

instance FromJSON CutOffPoint where
  parseJSON = withText "CutOffPoint" $ \t ->
    case lookup t cutOffNames of
      Just point -> pure point
      Nothing ->
        fail $
          "Unknown cutOffChecks value: "
            ++ T.unpack t
            ++ "; use one of "
            ++ intercalate ", " (map (T.unpack . fst) cutOffNames)

instance FromJSON TreeStyle where
  parseJSON (String "query") = pure QueryStyle
  parseJSON (String "resolution") = pure ResolutionStyle
  parseJSON _ = fail "Invalid value"

instance FromJSON IncludeTask where
  parseJSON (String "yes") = pure Yes
  parseJSON (Bool True) = pure Yes
  parseJSON (String "filtered") = pure Filtered
  parseJSON (String "no") = pure $ No ()
  parseJSON (Bool False) = pure $ No ()
  parseJSON _ = fail "Invalid value"

instance FromJSON IncludeHidden where
  parseJSON (String "yes") = pure Yes
  parseJSON (Bool True) = pure Yes
  parseJSON (String "filtered") = pure Filtered
  parseJSON _ = fail "Invalid value"

instance FromJSON Spec where
  parseJSON (String v) = case parse (parseSpec <* eof) "(spec)" (T.unpack v) of
    Left err -> fail $ show err
    Right s -> pure s
  parseJSON _ = fail "Invalid value type"

parseStatus :: Value -> Parser (Maybe (WithSeverity ()))
parseStatus (String "ignore") = pure Nothing
parseStatus (String "hint") = pure $ Just $ WithSeverity CA.Hint ()
parseStatus (String "warn") = pure $ Just $ WithSeverity CA.Warn ()
parseStatus (String "reject") = pure $ Just $ WithSeverity CA.Error ()
parseStatus _ = fail "status must be one of: 'ignore', 'hint', 'warn', or 'reject'"

parseStage :: Value -> Parser CheckStage
parseStage (String "before-tests") = pure BeforeTests
parseStage (String "after-tests") = pure AfterTests
parseStage _ = fail "stage must be one of: 'before-tests', 'after-tests'"

withRuleParser
  :: forall a b
   . (FieldNames (Rep a), FromJSON a, Typeable b)
  => (CodeAnalysisRuleConfig a -> b)
  -> Maybe CheckStage
  -> Value
  -> Parser b
withRuleParser cons fixedStage = withObject (typeName @b) $ \v -> do
  mStatus <- v .:? "status"
  status <- maybe (pure Nothing) parseStatus mStatus

  case status of
    Nothing -> do
      rejectUnknownFields ["status"] v
      pure $ cons Nothing
    Just base -> do
      stage <- case fixedStage of
        Just s -> pure s
        Nothing -> do
          mStage <- v .:? "stage"
          maybe (pure AfterTests) parseStage mStage

      case fromJSON (Object v) of
        Error err -> fail $ show err
        Success extra -> do
          let knownFields = "status" : recordFieldNames @a
          rejectUnknownFields (["stage" | isNothing fixedStage] ++ knownFields) v
          pure $ cons $ Just (extra <$ base, stage)

instance FromJSON SingletonVariablesConfig where
  parseJSON = withRuleParser SingletonVariablesConfig Nothing

instance FromJSON AdditionalMessage where
  parseJSON = withObject "AdditionalMessage" $ \v ->
    AdditionalMessage
      <$> v .:? "additionalMessage"

instance FromJSON InliningConfig where
  parseJSON = withRuleParser InliningConfig Nothing

instance FromJSON CutUsageConfig where
  parseJSON = withRuleParser CutUsageConfig Nothing

instance FromJSON IgnoredPredicates where
  parseJSON = withObject "IgnoredPredicates" $ \v ->
    IgnoredPredicates
      <$> v .:? "ignorePredicates" .!= []

instance FromJSON InconsistentAritiesConfig where
  parseJSON = withRuleParser InconsistentAritiesConfig Nothing

instance FromJSON UngroupedDefinitionsConfig where
  parseJSON = withRuleParser UngroupedDefinitionsConfig Nothing

instance FromJSON RecursionConfig where
  parseJSON = withRuleParser RecursionConfig Nothing

instance FromJSON Signature where
  parseJSON (String s) = case T.split (== '/') s of
    [name, arity] -> case T.readMaybe $ T.unpack arity of
      Just arity' | arity' >= 0 -> pure $ Signature (T.unpack name) arity'
      _ -> fail "Invalid arity: expected a non-negative integer"
    _ -> fail "Invalid value"
  parseJSON _ = fail "Invalid value type"

instance FromJSON ForbiddenPredicatesConfig where
  parseJSON = withArray "ForbiddenPredicatesConfig" $ \v ->
    ForbiddenPredicatesConfig . Set.fromList <$> traverse parseJSON (toList v)

instance FromJSON EarlyRecursionConfig where
  parseJSON = withRuleParser EarlyRecursionConfig Nothing

instance FromJSON SymbolOverloadConfig where
  parseJSON = withRuleParser SymbolOverloadConfig Nothing

instance FromJSON TimeoutDivisor where
  parseJSON = withObject "TimeoutDivisor" $ \v -> do
    divisor <- v .:? "timeoutDivisor" .!= 1

    if divisor <= 0
      then fail "timeoutDivisor must be greater than zero"
      else pure $ TimeoutDivisor divisor

instance FromJSON RedundantCodeConfig where
  parseJSON = withRuleParser RedundantCodeConfig (Just AfterTests)

instance FromJSON CodeAnalysisConfig where
  parseJSON = withObject "CodeAnalysisConfig" $ \v -> do
    rejectUnknownFields (recordFieldNames @CodeAnalysisConfig) v

    CodeAnalysisConfig
      <$> v .:? "singletonVariables" .!= SingletonVariablesConfig Nothing
      <*> v .:? "cutUsage" .!= CutUsageConfig Nothing
      <*> v .:? "inconsistentArities" .!= InconsistentAritiesConfig Nothing
      <*> v .:? "ungroupedDefinitions" .!= UngroupedDefinitionsConfig Nothing
      <*> v .:? "recursion" .!= RecursionConfig Nothing
      <*> v .:? "forbiddenPredicates" .!= ForbiddenPredicatesConfig Set.empty
      <*> v .:? "earlyRecursion" .!= EarlyRecursionConfig Nothing
      <*> v .:? "inlining" .!= InliningConfig Nothing
      <*> v .:? "symbolOverload" .!= SymbolOverloadConfig Nothing
      <*> v .:? "redundantCode" .!= RedundantCodeConfig Nothing

instance FromJSON TaskConfig where
  parseJSON = withObject "TaskConfig" $ \v -> do
    rejectUnknownFields (recordFieldNames @TaskConfig) v

    mainTestTO <- v .:? "mainTestTimeout" .!= 10000

    when (mainTestTO < 0) $ fail "mainTestTimeout must be non-negative"

    TaskConfig mainTestTO
      <$> v .:? "treeStyle" .!= QueryStyle
      <*> v .:? "includeTaskDefinitions" .!= Yes
      <*> v .:? "includeHiddenDefinitions" .!= Yes
      <*> v .:? "allowListPatternMatching" .!= True
      <*> v .:? "showSWISHButton" .!= False
      <*> v .:? "codeAnalysis" .!= emptyCodeAnalysisConfig
      <*> v .:? "specifications" .!= []
      <*> v .:? "rigorousValidation" .!= True
      <*> v .:? "errorOnFirstTimeout" .!= False
      <*> v .:? "cutOffChecks" .!= NoCutOff

parseInstance :: String -> Either ParseError TaskInstance
parseInstance = parse (configuration <* eof) "(config)"

configuration
  :: Parsec
       String
       ()
       TaskInstance
configuration = do
  ls <- lines <$> anyChar `manyTill` eof
  case breakWhen ("---" `isPrefixOf`) ls of
    (rawCfgLs : taskLs : solutionLs : optionalLs) -> case decodeEither' (BS.pack $ unlines rawCfgLs) of
      Left err -> fail $ show err
      Right taskCfg -> do
        when (length optionalLs > 1) $
          fail "There is only one optional section allowed but multiple provided."

        let
          hiddenPredicateCode = if null optionalLs then [] else unlines $ fromJust $ listToMaybe optionalLs
          taskCode = unlines taskLs

        (visibleDefs', hiddenDefs', sampleSol) <- case consultString taskCode of
          Left err -> fail $ "Failed to load task definitions: " ++ show err
          Right visibleDefs -> case consultString hiddenPredicateCode of
            Left err -> fail $ "Failed to load hidden definitions: " ++ show err
            Right hiddenDefs -> case consultString $ unlines solutionLs of
              Left err -> fail $ "Failed to load sample solution: " ++ show err
              Right sampleProgram -> pure (visibleDefs, hiddenDefs, sampleProgram)

        pure $
          TaskInstance {
            taskConfig = taskCfg
            , sampleSolution = sampleSol
            , taskDescription = taskCode
            , visiblePredicates = visibleDefs'
            , hiddenPredicates = hiddenDefs'
            }
    _ -> fail "Config does not include the required sections: config, task, sample solution"

parseSpec :: Parsec String () Spec
parseSpec = try newPredDeclParser <|> specLine
  where
    specLine =
      (\f g h i -> f . g . h . i)
        <$> localTimeoutAnn
        <*> negativeFlag
        <*> withTreeFlag
        <*> hiddenFlag
        <*> do
          spaces
          q <- terms
          ( do
              char ':' >> optional (char ' ')
              queryWithAnswers q . map (: []) <$> terms
            )
            <|> pure (statementToCheck q)

    newPredDeclParser = do
      void $ string "new"
      spaces
      t <- term
      spaces
      void $ char ':'
      spaces
      desc <- many1 anyChar
      pure $ newPredDecl t desc

    localTimeoutAnn =
      option id $
        localTimeout . read
          <$> between (char '[') (char ']') (many1 digit)
          <* spaces

    negativeFlag = option id $ negative <$ char '-'

    hiddenFlag =
      option id $
        char '!'
          >> hidden
            <$> option "" (try (between (char '(') (char ')') description))

    withTreeFlag =
      option id $
        (char '@' >> return withTree)
          <|> (char '#' >> return withTreeNegative)

    description =
      try (between (char '"') (char '"') (descriptionMsg "\""))
        <|> try (between (char '\'') (char '\'') (descriptionMsg "'"))
        <|> descriptionMsg ")"

    descriptionMsg :: String -> Parsec String () String
    descriptionMsg end = many (noneOf end)

defaultOptions :: Requirement -> Spec
defaultOptions = Spec Visible DontShowTree PositiveResult GlobalTimeout

breakWhen :: (a -> Bool) -> [a] -> [[a]]
breakWhen _ [] = [[]]
breakWhen p xs =
  let (before, after) = break p xs
  in before : case after of
       [] -> []
       (_ : xs') -> breakWhen p xs'

queryWithAnswers :: [Term] -> [[Term]] -> Spec
queryWithAnswers q as = defaultOptions $ QueryWithAnswers q as

statementToCheck :: [Term] -> Spec
statementToCheck ts = defaultOptions $ StatementToCheck ts

hidden :: String -> Spec -> Spec
hidden s spec = spec {specVisibility = Hidden s}

withTree :: Spec -> Spec
withTree spec = spec {specVisualize = ShowTree}

withTreeNegative :: Spec -> Spec
withTreeNegative = negative . withTree

newPredDecl :: Term -> String -> Spec
newPredDecl t s = defaultOptions $ NewPredDecl t s

negative :: Spec -> Spec
negative spec = spec {specExpection = NegativeResult}

localTimeout :: Int -> Spec -> Spec
localTimeout d spec = spec {specTimeout = LocalTimeout d}
