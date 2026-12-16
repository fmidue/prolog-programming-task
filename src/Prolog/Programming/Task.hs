{-# LANGUAGE LambdaCase #-}
{-# LANGUAGE NamedFieldPuns #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE Rank2Types #-}
{-# LANGUAGE RecordWildCards #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# HLINT ignore "Use unless" #-}
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}

module Prolog.Programming.Task (
  checkTask,
  displaySampleSolution,
  exampleConfig,
  verifyConfig,
  describeTask,
  taskDefinitions,
  taskDefinitionsIncluded,
  initialTask,
  displaySWISHButton,
  TaskInstance,
  toInstance,
) where

import Prolog.Programming.Data
import Prolog.Programming.ExampleConfig
import Prolog.Programming.Helper (Arity, escalateSeverity)
import Prolog.Programming.Parser (parseInstance)
import Prolog.Programming.Types (CutOffPoint (..))
import Prolog.Programming.TestRunner

import Control.Monad (when)
import Control.Monad.Trans (MonadIO (liftIO))

import Data.ByteString (ByteString)
import Data.Either (fromRight)
import Data.List (intercalate)
import Data.List.NonEmpty (NonEmpty (..))
import Data.Maybe (mapMaybe)
import Data.Text.Lazy (pack)
import Data.Void (absurd)

import Language.Prolog (
  Atom,
  Clause (..),
  ProgramClause,
  Term (..),
  Unifier,
  prettifyClause,
  prettifyTerm,
  prettifyVariableName,
 )
import Language.Prolog.GraphViz (Graph, asInlineSvgWith)
import Language.Prolog.GraphViz.Formatting (GraphFormatting, queryStyle, resolutionStyle)

import Data.Generics (Data, everywhere, mkT)
import Data.List.Extra (notNull, nubOrd)
import Data.Tuple.Extra (uncurry3)
import GHC.Utils.Misc (partitionWith)
import Prolog.Programming.CodeAnalysis (checkForProblems, displayProblems)
import Prolog.Programming.CodeAnalysis.Config (configuredRules)
import Prolog.Programming.CodeAnalysis.Other.RedundantCode (checkForRedundantCode)
import Prolog.Programming.CodeAnalysis.Types (
  CheckStage (..),
  CodeAnalysisConfig (..),
  EarlyRecursionConfig (..),
  IgnoredPredicates (IgnoredPredicates),
  InconsistentAritiesConfig (InconsistentAritiesConfig),
  RecursionConfig (..),
  RedundantCodeConfig (RedundantCodeConfig),
  Severity (..),
  SingletonVariablesConfig (SingletonVariablesConfig),
  SymbolOverloadConfig (SymbolOverloadConfig),
  TimeoutDivisor (..),
  UngroupedDefinitionsConfig (UngroupedDefinitionsConfig),
  WithSeverity (..),
 )
import Prolog.Programming.Types (
  Expection (..),
  Include (..),
  IncludeHidden,
  IncludeTask,
  Requirement (..),
  Spec (..),
  TaskConfig (..),
  TaskInstance (..),
  TreeStyle (..),
  Visibility (..),
 )
import Text.PrettyPrint.Leijen.Text (
  Doc,
  align,
  empty,
  indent,
  line,
  linebreak,
  nest,
  parens,
  punctuate,
  semi,
  text,
  vcat,
  vsep,
  (<$$>),
  (<+>),
 )

verifyConfig :: (MonadFail m, MonadIO m) => Config -> m ()
verifyConfig cfg = case parseInstance cfg of
  Left err -> fail $ show err
  Right inst@TaskInstance {taskConfig = taskCfg@TaskConfig {..}, ..} ->
    let solutionErrorDisplay err = fail $ "Failure during check of sample solution:\n" ++ show err
    in do
         when (includeHiddenDefinitions == Yes && showSWISHButton && notNull hiddenPredicates) $
           fail "SWISH Button must not be enabled together with unfiltered hidden predicates."

         when
           ( any
               ( \case
                   (WithSeverity Hint _, BeforeTests) -> True
                   (WithSeverity Warn _, BeforeTests) -> True
                   _ -> False
               )
               $ configuredRules codeAnalysis undefined
           )
           $ fail "Code analysis configs using the 'before-tests' stage must use the 'reject' status"

         case (recursion codeAnalysis, earlyRecursion codeAnalysis) of
           ( RecursionConfig (Just (WithSeverity Error _, _))
             , EarlyRecursionConfig (Just _)
             ) -> fail "You cannot enable the earlyRecursion checker when recursion is forbidden."
           _ -> pure ()

         when rigorousValidation $
           checkTask
             solutionErrorDisplay
             (const $ pure ())
             (const $ pure ())
             ( inst {
                 taskConfig =
                   taskCfg {
                     codeAnalysis = escalateAndEnableSelectedChecks codeAnalysis
                     -- The sample solution is the reference the grading is judged
                     -- against, so the cut-off must not weaken this check.
                     , cutOffChecks = NoCutOff
                     }
                 , sampleSolution = undefined
                 }
             )
             sampleSolution
  where
    withError a = Just (WithSeverity Error a, BeforeTests)

    escalate :: Data a => a -> a
    escalate = everywhere (mkT (\(_ :: CheckStage) -> BeforeTests)) . escalateSeverity

    escalateAndEnableSelectedChecks CodeAnalysisConfig {..} =
      CodeAnalysisConfig {
        singletonVariables = SingletonVariablesConfig $ withError ()
        , cutUsage = escalate cutUsage
        , inconsistentArities = InconsistentAritiesConfig $ withError $ IgnoredPredicates []
        , ungroupedDefinitions = UngroupedDefinitionsConfig $ withError ()
        , recursion = escalate recursion
        , forbiddenPredicates
        , earlyRecursion = escalate earlyRecursion
        , inlining = escalate inlining
        , symbolOverload = SymbolOverloadConfig $ withError ()
        , redundantCode = RedundantCodeConfig $ Just (WithSeverity Error (TimeoutDivisor 1), AfterTests)
        }

toInstance :: Config -> TaskInstance
toInstance = fromRight (error "config should have been validated before") . parseInstance

describeTask :: TaskInstance -> Doc
describeTask TaskInstance {taskDescription} =
  text $ pack taskDescription

initialTask :: TaskInstance -> Code
initialTask TaskInstance {taskConfig = TaskConfig {specifications}} =
  if null newDecls
    then ""
    else
      foldr
        ( \desc s ->
            "% Define predicate for '"
              ++ desc
              ++ "' below this line\n \n\n"
              ++ s
        )
        "% Any additional definitions can go below this line"
        newDecls
  where
    newDecls = mapMaybe (\(Spec _ _ _ _ r) -> newPredDesc r) specifications
    newPredDesc (NewPredDecl _ desc) = Just desc
    newPredDesc StatementToCheck {} = Nothing
    newPredDesc QueryWithAnswers {} = Nothing

taskDefinitions :: TaskInstance -> [Clause]
taskDefinitions TaskInstance {visiblePredicates} = map (uncurry3 Clause) visiblePredicates

taskDefinitionsIncluded :: TaskInstance -> Bool
taskDefinitionsIncluded TaskInstance {taskConfig = TaskConfig {..}} = case includeTaskDefinitions of
  Yes -> True
  Filtered -> True
  No () -> False

displaySWISHButton :: TaskInstance -> Bool
displaySWISHButton TaskInstance {taskConfig = TaskConfig {..}} = showSWISHButton

{- | Runs the following checks in this order:

1. Does the program parse?
2. Does the program respect a configured ban of head/tail pattern-matching on lists?
3. Are all required predicates-to-be-defined present?
4. Is the specification (the tests) fulfilled by the program together with task and hidden predicates?
5. Does the code analysis - minus dead code detection - run through without rejections?
6. Is there no dead code?

The procedure aborts once the first check fails.
-}
checkTask
  :: MonadIO m
  => (forall a. Doc -> m a)
  -> (Doc -> m ())
  -> (ByteString -> m ())
  -> TaskInstance
  -> [ProgramClause]
  -> m ()
checkTask reject inform drawPicture TaskInstance {taskConfig = TaskConfig {..}, ..} inProg =
  let
    drawTree tree = do
      svg <- liftIO $ asInlineSvgWith (grabFormatting treeStyle) tree
      drawPicture svg

    factProg =
      filter (taskFilter includeTaskDefinitions inProg) visiblePredicates
        ++ filter (hiddenFilter includeHiddenDefinitions inProg) hiddenPredicates
  in
    do
      when (not allowListPatternMatching) $
        case containsHeadTailPattern inProg of
          Nothing -> pure ()
          Just t -> reject . text . pack $ "forbidden use of head/tail-list-matching in " ++ prettifyClause t

      newDefs <- case findNewPredicateDefs specifications inProg of
        (matchReport, Nothing) -> do
          let errMsg =
                text "Error while looking for required predicates."
                  <$$> text "Using the following definitions for required predicates:"
                  <$$> matchReport
          [] <$ reject errMsg
        (matchReport, Just newDefs) -> do
          when (requiresNewPredicates specifications)
            $ inform
            $ text "Using the following definitions for required predicates:"
              <$$> matchReport
          pure newDefs

      let (rulesBeforeTests, rulesAfterTests) =
            partitionWith
              (\(rule, stage) -> (if stage == BeforeTests then Left else Right) rule)
              $ configuredRules codeAnalysis factProg

      when (cutOffChecks > CutOffBeforeTests) $ do
        case checkForProblems inProg rulesBeforeTests of
          [] -> pure ()
          pbs -> either reject undefined $ displayProblems pbs

      when (cutOffChecks > CutOffBeforeTestRunner) $ do
        testResult <-
          liftIO $
            testRunner
              mainTestTimeout
              (TimeoutDivisor 1)
              errorOnFirstTimeout
              factProg
              inProg
              specifications
              newDefs
        case testResult of
          (Finished AllOk, (passed, _)) ->
            inform $
              vcat
                [ text "Ok"
                , text (pack $ unwords [show passed, plural passed "test was" "tests were", "run"])
                ]
          (Finished (SomeTimeouts (t :| ts)), (passed, _)) -> do
            let testsRun = passed + 1 + length ts
            reject $
              vcat
                [ text "No."
                , text (pack $ unwords [show testsRun, plural testsRun "test was" "tests were", "run"])
                ]
                <> nested
                  ( line
                      <> describeSpec t
                      <> nested (line <> text "*it appears to be non-terminating* (test case timeout)")
                      <> line
                      <> if not (null ts)
                        then
                          text
                            ( pack $
                                show (length ts)
                                  ++ " additional test "
                                  ++ plural (length ts) "case" "cases"
                                  ++ " also timed out"
                            )
                        else empty
                  )
          (Aborted reason, (passed, notRun)) -> do
            let (reasonDoc, mTree) = explainReason reason
            inform $
              vcat
                [ text "No."
                , text (pack $ unwords [show (passed + 1), plural (passed + 1) "test was" "tests were", "run"])
                , text "The following test case failed:"
                ]
                <> reasonDoc
            maybe (pure ()) drawTree mTree
            reject
              ( text . pack $
                  "tests passed: "
                    ++ show passed
                    ++ if notRun > 0 -- only show remaining tests if there is at least one test that was not run
                      then ", tests not run: " ++ show notRun
                      else ""
              )

      when (cutOffChecks > CutOffBeforeAfterTests) $ do
        case checkForProblems inProg rulesAfterTests of
          [] -> pure ()
          pbs -> either reject inform $ displayProblems pbs

      when (cutOffChecks > CutOffBeforeRedundantCode) $ do
        case redundantCode codeAnalysis of
          RedundantCodeConfig Nothing -> pure ()
          RedundantCodeConfig (Just (WithSeverity severity timeoutDivisor, AfterTests)) -> do
            let checker p =
                  allTestResultsAreOkay . fst
                    <$> testRunner mainTestTimeout timeoutDivisor True factProg p specifications newDefs
            redundantCodeProblem <- liftIO $ checkForRedundantCode checker inProg

            case redundantCodeProblem of
              Nothing -> pure ()
              Just problem -> either reject inform $ displayProblems [WithSeverity severity problem]
          RedundantCodeConfig _ -> error "BeforeTests cannot possibly occur here"

displaySampleSolution
  :: (Doc -> m ())
  -> TaskInstance
  -> m ()
displaySampleSolution inform TaskInstance {sampleSolution} =
  inform
    $ vsep
    $ (text (pack "A sample solution for this task is:") <> linebreak)
      : map (text . pack . prettifyClause . uncurry3 Clause) sampleSolution

taskFilter :: IncludeTask -> [ProgramClause] -> ProgramClause -> Bool
taskFilter Yes _ = const True
taskFilter No {} _ = const False
taskFilter Filtered prog = (`notElem` prog)

hiddenFilter :: IncludeHidden -> [ProgramClause] -> ProgramClause -> Bool
hiddenFilter Yes _ = const True
hiddenFilter (No x) _ = absurd x
hiddenFilter Filtered prog = \(name, args, _) ->
  let lengthArgs = length args
  in all (\(name', args', _) -> name /= name' || lengthArgs /= length args') prog

plural :: (Eq a, Num a) => a -> b -> b -> b
plural 1 x _ = x
plural _ _ y = y

explainReason :: AbortReason Spec (Maybe [Unifier]) -> (Doc, Maybe Graph)
explainReason = explainResult
  where
    explainResult (OnErrorMsg x msg) =
      ( nested $
          line
            <> vcat
              [ describeSpec x
              , text "The following error occurred:" <> nested (line <> text (pack msg))
              ]
      , Nothing
      )
    explainResult (OnWrong x@(Spec (Hidden _) _ _ _ _) _ _) =
      (nested $ line <> describeSpec x, Nothing)
    explainResult (OnWrong x mTree mActual) =
      ( nested $
          line
            <> describeSpec x
            <$$> resultMsg mActual
              <> treeMsg mTree
      , mTree
      )
    explainResult (FirstTimeout x) =
      ( nested $
          line
            <> vcat
              [ describeSpec x
              , text "The test case timed out."
              ]
      , Nothing
      )

treeMsg :: Maybe Graph -> Doc
treeMsg = maybe empty (const (line <> text "Derivation tree:"))

resultMsg :: Maybe [Unifier] -> Doc
resultMsg Nothing =
  text "Your submission is not general enough."
    <$$> text "(Your program does not work correctly on arbitrary data.)"
resultMsg (Just actual) =
  text "Your"
    <> align
      ( text " submission gives:"
          <$$> if null actual then text "false" else vcat $ punctuate semi $ map (text . pack . printUnifier) actual
      )

nested :: Doc -> Doc
nested = nest 4

{- |
pretty-print the interpreter result
-}

-- printResult :: [Unifier] -> String
-- printResult [] = "false"
-- printResult us = intercalate ";\n" $
--   map printUnifier $ nub us

printUnifier :: Unifier -> String
printUnifier [] = "true"
printUnifier xs = intercalate ", " $ map (\(x, t) -> prettifyVariableName x ++ " = " ++ prettifyTerm t) xs

describeSpec :: Spec -> Doc
describeSpec (Spec (Hidden str) _ _ _ _) =
  text . pack $
    "(a hidden test" ++ str ++ ")"
describeSpec (Spec Visible _ e _ (StatementToCheck query)) =
  text (pack $ showQuery query)
    <+> parens (text (pack "expected") <+> describeExp e)
  where
    describeExp PositiveResult = text "a positive result"
    describeExp NegativeResult = text "false"
describeSpec (Spec Visible _ _ _ (QueryWithAnswers query _)) =
  text . pack $
    "The result of the query " ++ show (showQuery query) ++ " is incorrect."
describeSpec (Spec Visible _ _ _ (NewPredDecl _ _)) = error "NewPredDecl should not be passed to describeSpec"

showQuery :: [Term] -> String
showQuery query = "?- " ++ intercalate ", " (map prettifyTerm query) ++ "."

-- | Working with predicates whose name is unknown at configuration time
isNewPredDecl :: Spec -> Bool
isNewPredDecl (Spec _ _ _ _ NewPredDecl {}) = True
isNewPredDecl _ = False

requiresNewPredicates :: [Spec] -> Bool
requiresNewPredicates = any isNewPredDecl

findNewPredicateDefs :: [Spec] -> [ProgramClause] -> (Doc, Maybe [(Atom, Atom)])
findNewPredicateDefs specs clauses = (report, result)
  where
    newDecls = mapMaybe extractNewDeclArgs specs
    extractNewDeclArgs (Spec _ _ _ _ (NewPredDecl tl desc)) = Just (tl, desc)
    extractNewDeclArgs (Spec _ _ _ _ QueryWithAnswers {}) = Nothing
    extractNewDeclArgs (Spec _ _ _ _ StatementToCheck {}) = Nothing

    clauseHeads = nubOrd $ map (\(name, args, _) -> (name, length args)) clauses

    matching = zipWith match newDecls (map Just clauseHeads ++ repeat Nothing)
    report = vcat $ map reportMatch matching
    result = traverse fromSuccess matching

    match :: (Term, String) -> Maybe (Atom, Int) -> MatchResult
    match (tl@(Struct _ args), desc) (Just (tr, ar))
      | expectedAr /= ar = WrongArity (desc, expectedAr) (tr, ar)
      | otherwise = MatchSuccess tl tr desc
      where
        expectedAr = length args
    match (Struct {}, desc) Nothing = MissingPredicate desc
    match _ _ = error "can't match definitions: term is not a predicate"

data MatchResult
  = MatchSuccess Term Atom String
  | WrongArity (String, Arity) (Atom, Arity)
  | MissingPredicate String

fromSuccess :: MatchResult -> Maybe (Atom, Atom)
fromSuccess (MatchSuccess (Struct name _) tr _) = Just (name, tr)
fromSuccess _ = Nothing

reportMatch :: MatchResult -> Doc
reportMatch (MatchSuccess _ tr desc) = text $ pack $ "- " <> desc <> ": " <> tr
reportMatch (WrongArity (desc, expectedAr) (tr, ar)) =
  text (pack $ "- " <> desc <> ":")
    <$$> indent
      4
      ( text
          ( "Trying to use your definition "
              <> pack (show tr)
              <> " but the predicate does not have the correct arity."
          )
          <$$> text
            ( pack $
                unwords
                  [ "Expected a predicate with"
                  , show expectedAr
                  , plural expectedAr "argument," "arguments,"
                  , "but"
                  , show tr
                  , "has"
                  , show ar ++ "."
                  ]
            )
      )
reportMatch (MissingPredicate desc) = text $ pack $ "- " <> desc <> ": no definition found"

grabFormatting :: TreeStyle -> GraphFormatting
grabFormatting QueryStyle = queryStyle
grabFormatting ResolutionStyle = resolutionStyle

containsHeadTailPattern :: [ProgramClause] -> Maybe Clause
containsHeadTailPattern [] = Nothing
containsHeadTailPattern ((name, args, goals) : clauses) =
  case hasHeadTailPattern (Struct name args) <> mconcat (map hasHeadTailPattern goals) of
    PatternFound -> Just $ Clause name args goals
    DontKnow -> containsHeadTailPattern clauses

hasHeadTailPattern :: Term -> HasHeadTailPattern
hasHeadTailPattern (Struct "." [_, Var _]) = PatternFound
hasHeadTailPattern (Struct _ xs) = mconcat $ map hasHeadTailPattern xs
hasHeadTailPattern Var {} = DontKnow
hasHeadTailPattern Cut {} = DontKnow

data HasHeadTailPattern = PatternFound | DontKnow

instance Semigroup HasHeadTailPattern where
  PatternFound <> _ = PatternFound
  DontKnow <> x = x

instance Monoid HasHeadTailPattern where
  mempty = DontKnow
