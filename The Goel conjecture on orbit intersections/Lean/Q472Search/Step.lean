module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

namespace Q472Search

/-- The local weight converts a single finite-place step into the normalized
logarithm of the absolute norm of the corresponding prime ideal. -/
public theorem step_weight {K : Type} [Field K] [NumberField K] (v : FinPlace K) :
    (Place.fin v).weight * step (Place.fin v) =
      Real.log (v.asIdeal.absNorm : ℝ) / (Module.finrank ℚ K : ℝ) :=
  weight_mul_step v

end Q472Search
