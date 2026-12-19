import OAI.NumberTheory.Transcendence.Geo.RET.Spec
import OAI.NumberTheory.Transcendence.Curves.Cover.Descent
import OAI.NumberTheory.Transcendence.Curves.Localization.Trace
import OAI.NumberTheory.Transcendence.Curves.Paths.Cuts
import OAI.NumberTheory.Transcendence.Geo.RET.Proof
import OAI.NumberTheory.Transcendence.Geo.Limit.Approximation
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Curves OAI.NumberTheory.Transcendence.Analytic

namespace Positive

-- Assembly from OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.RiemannExistence.
theorem ret_assembled : OAI.NumberTheory.Transcendence.Analytic.FiniteRET :=
  letI := Bipartite.assemblyStepFreeLine
  letI := Cover.RET.assemblyStep Kernel.SeparatorClaim.assemblyStep
  letI := Connectivity.assemblyStep
  FiniteRET.assemblyStep

end Positive
