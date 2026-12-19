import OAI.NumberTheory.Transcendence.Eff.QE
import OAI.NumberTheory.Transcendence.Eff.DNF
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegularProof
import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.Dolbeault
import OAI.NumberTheory.Transcendence.Geo.Log.DivisorProof
import OAI.NumberTheory.Transcendence.Geo.Log.ResidueProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.PuncturedProof
import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurityProof
import OAI.NumberTheory.Transcendence.Geo.QC.Projective
import OAI.NumberTheory.Transcendence.Geo.Log.EvalProof
import OAI.NumberTheory.Transcendence.Geo.Analytic.RungeVanishing
import OAI.NumberTheory.Transcendence.Geo.QC.GAGAProof
import OAI.NumberTheory.Transcendence.Geo.Log.OpenProof
import OAI.NumberTheory.Transcendence.Geo.Log.ComparisonProof
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import OAI.NumberTheory.Transcendence.Geo.QC.DirectImage
import OAI.NumberTheory.Transcendence.Deep.Artin.BettiProof
import OAI.NumberTheory.Transcendence.Geo.Deligne.GeometryAssembly
import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
import OAI.NumberTheory.Transcendence.Geo.Deligne.BuildComparison
import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.Geo.Deligne.MixedAssembly

theorem OAI.NumberTheory.Transcendence.Effective.EffQE.assembled :
    OAI.NumberTheory.Transcendence.Effective.EffQE :=
  @OAI.NumberTheory.Transcendence.Effective.EffQE.assemblyStep

theorem OAI.NumberTheory.Transcendence.Geo.SA.QE.assembled :
    OAI.NumberTheory.Transcendence.Geo.SA.QE :=
  @OAI.NumberTheory.Transcendence.Effective.DNF.assemblyStepQE
    (@OAI.NumberTheory.Transcendence.Effective.EffQE.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.SATopology.assembled :
    OAI.NumberTheory.Transcendence.Geo.SATopology :=
  @OAI.NumberTheory.Transcendence.Geo.SATopology.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SA.QE.assembled)

theorem OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled :
    OAI.NumberTheory.Transcendence.Betti.AnRegular :=
  @OAI.NumberTheory.Transcendence.Betti.AnRegular.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.SATopology.assembled)

theorem OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled :
    OAI.NumberTheory.Transcendence.Cell.HBFinite :=
  @OAI.NumberTheory.Transcendence.Cell.HBFinite.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled :
    OAI.NumberTheory.Transcendence.Analytic.FilteredComparison :=
  @OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assemblyStep

theorem OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled :
    OAI.NumberTheory.Transcendence.LogSch.DivisorFacts :=
  @OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assemblyStep

theorem OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.assembled :
    OAI.NumberTheory.Transcendence.SnPair.ResidueFacts :=
  @OAI.NumberTheory.Transcendence.SnPair.assemblyStepResidue
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)

theorem OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assembled :
    OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation :=
  @OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assemblyStep

theorem OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled :
    OAI.NumberTheory.Transcendence.Analytic.LogPurity :=
  @OAI.NumberTheory.Transcendence.Analytic.LogPurity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.FilteredComparison.assembled)
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)
    (@OAI.NumberTheory.Transcendence.SnPair.ResidueFacts.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.Punctured.Calculation.assembled)

theorem OAI.NumberTheory.Transcendence.QC.CohFinite.assembled.{«u»} :
    OAI.NumberTheory.Transcendence.QC.CohFinite.{«u»} :=
  @OAI.NumberTheory.Transcendence.QC.CohFinite.assemblyStep.{«u»}

theorem OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled :
    OAI.NumberTheory.Transcendence.LogFam.EvalFacts :=
  @OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assemblyStep
    (@OAI.NumberTheory.Transcendence.QC.CohFinite.assembled.{0})

theorem OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assembled :
    OAI.NumberTheory.Transcendence.Analytic.RungeVanishing :=
  @OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assemblyStep

theorem OAI.NumberTheory.Transcendence.QC.GAGA.assembled :
    OAI.NumberTheory.Transcendence.QC.GAGA :=
  @OAI.NumberTheory.Transcendence.QC.GAGA.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.RungeVanishing.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.LogOpenComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.LogComparison :=
  @OAI.NumberTheory.Transcendence.Geo.LogComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.LogSch.DivisorFacts.assembled)
    (@OAI.NumberTheory.Transcendence.LogFam.EvalFacts.assembled)
    (@OAI.NumberTheory.Transcendence.QC.GAGA.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogOpenComparison.assembled)

theorem OAI.NumberTheory.Transcendence.Resolution.assembled :
    OAI.NumberTheory.Transcendence.Resolution :=
  @OAI.NumberTheory.Transcendence.Resolution.assemblyStep

theorem OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{«a», «b»} :
    OAI.NumberTheory.Transcendence.TopSite.LocalSlice.{«a», «b»} :=
  @OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assemblyStep.{«a», «b»}

theorem OAI.NumberTheory.Transcendence.BettiExcision.assembled :
    OAI.NumberTheory.Transcendence.BettiExcision :=
  @OAI.NumberTheory.Transcendence.BettiExcision.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})

theorem OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled :
    OAI.NumberTheory.Transcendence.Deligne.RatioBlowup :=
  @OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assemblyStep

theorem OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assembled :
    OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs :=
  @OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assemblyStep

theorem OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled :
    OAI.NumberTheory.Transcendence.Deligne.ValDensity :=
  @OAI.NumberTheory.Transcendence.Deligne.ValDensity.assemblyStep
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.SnPair.ProjectiveInputs.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.DRComparison :=
  @OAI.NumberTheory.Transcendence.Geo.DRComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Resolution.assembled)
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)
    (@OAI.NumberTheory.Transcendence.BettiExcision.assembled)
    (@OAI.NumberTheory.Transcendence.TopSite.LocalSlice.assembled.{0, 0})
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled)

theorem OAI.NumberTheory.Transcendence.ZigComparison.assembled :
    OAI.NumberTheory.Transcendence.ZigComparison :=
  @OAI.NumberTheory.Transcendence.ZigComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Betti.AnRegular.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.Comparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.Comparison :=
  @OAI.NumberTheory.Transcendence.Geo.Comparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.DRComparison.assembled)
    (@OAI.NumberTheory.Transcendence.ZigComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Cell.HBFinite.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assembled :
    OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered :=
  @OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assemblyStep
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.LogComparison.assembled)
    (@OAI.NumberTheory.Transcendence.Geo.Comparison.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.RatioBlowup.assembled)
    (@OAI.NumberTheory.Transcendence.Deligne.ValDensity.assembled)

theorem OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assembled :
    OAI.NumberTheory.Transcendence.Geo.HodgeComparison :=
  @OAI.NumberTheory.Transcendence.Geo.HodgeComparison.assemblyStep
    (@OAI.NumberTheory.Transcendence.Geo.AnalyticFiltered.assembled)
    (@OAI.NumberTheory.Transcendence.Analytic.LogPurity.assembled)
