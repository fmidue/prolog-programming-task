{-# LANGUAGE DeriveAnyClass #-}
{-# LANGUAGE DeriveDataTypeable #-}
{-# LANGUAGE DeriveGeneric #-}
{-# LANGUAGE FlexibleContexts #-}
{-# LANGUAGE StandaloneDeriving #-}
{-# LANGUAGE UndecidableInstances #-}
{-# OPTIONS_GHC -Wno-orphans #-}

module Prolog.Programming.Types where

import Autolib.Reader (Reader)
import Autolib.ToDoc (ToDoc)
import Data.Data (Data)
import Data.Void (Void)
import GHC.Generics (Generic)
import Language.Prolog (ProgramClause, Term (..), VariableName (..))
import Prolog.Programming.CodeAnalysis.Types (CodeAnalysisConfig)
import Prolog.Programming.Data (Code)

type TimeoutDuration = Int

data TreeStyle = QueryStyle | ResolutionStyle
  deriving (Data, Generic, Reader, Show, ToDoc)

{- | The stage at which grading stops. Every check that comes before the point
still runs; every later check is skipped, which makes grading cheaper. The
constructors are ordered from the earliest cut to no cut at all, so
@cutOffChecks <= p@ means "stage p is skipped".
-}
data CutOffPoint
  = CutOffBeforeTests
  | CutOffBeforeTestRunner
  | CutOffBeforeAfterTests
  | CutOffBeforeRedundantCode
  | NoCutOff
  deriving (Data, Eq, Generic, Ord, Reader, Show, ToDoc)

type IncludeTask = Include ()

type IncludeHidden = Include Void

data Include a = Yes | Filtered | No a
  deriving (Data, Eq, Generic, Reader, Show, ToDoc)

type AllowListMatching = Bool

type ShowSWISHButton = Bool

data TaskConfig = TaskConfig {
  mainTestTimeout :: TimeoutDuration
  , treeStyle :: TreeStyle
  , includeTaskDefinitions :: IncludeTask
  , includeHiddenDefinitions :: IncludeHidden
  , allowListPatternMatching :: AllowListMatching
  , showSWISHButton :: ShowSWISHButton
  , codeAnalysis :: CodeAnalysisConfig
  , specifications :: [Spec]
  , rigorousValidation :: Bool
  , errorOnFirstTimeout :: Bool
  , cutOffChecks :: CutOffPoint
  }
  deriving (Data, Generic, Reader, Show, ToDoc)

data TaskInstance = TaskInstance {
  taskConfig :: TaskConfig
  , sampleSolution :: [ProgramClause]
  , taskDescription :: Code
  , visiblePredicates :: [ProgramClause]
  , hiddenPredicates :: [ProgramClause]
  }
  deriving (Generic, Reader, Show, ToDoc)

data Spec = Spec {
  specVisibility :: Visibility
  , specVisualize :: Visualize
  , specExpection :: Expection
  , specTimeout :: Timeout
  , specRequirement :: Requirement
  }
  deriving (Data, Generic, Reader, Show, ToDoc)

data Visibility = Hidden String | Visible
  deriving (Data, Generic, Reader, Show, ToDoc)

data Visualize = ShowTree | DontShowTree
  deriving (Data, Generic, Reader, Show, ToDoc)

data Expection = PositiveResult | NegativeResult
  deriving (Data, Generic, Reader, Show, ToDoc)

data Timeout = GlobalTimeout | LocalTimeout Int
  deriving (Data, Generic, Reader, Show, ToDoc)

data Requirement
  = StatementToCheck [Term]
  | QueryWithAnswers [Term] [[Term]]
  | NewPredDecl Term String
  deriving (Data, Generic, Reader, Show, ToDoc)

deriving instance Reader VariableName
deriving instance ToDoc VariableName

deriving instance Reader Term
deriving instance ToDoc Term
