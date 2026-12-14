import Q473.HeightBridge.Arithmetic

namespace Q473.Height

/-- Replace the absolute height of the generated subfield by the weighted
sum in the ambient field, simultaneously in the whole variable-field statement. -/
theorem relative_bound_of_generated
    (data : ∀ K : Type, [Field K] → [NumberField K] → FieldPlaces K)
    (generated : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K)
    (localSum : ∀ (K : Type) [Field K] [NumberField K] (x : Option Unit → K),
      (Set.range x).Finite →
      _root_.Height.logHeight x / Module.finrank ℚ K =
        ∑ᶠ v, (data K).weight v * Real.log (⨆ i, (data K).abv v (x i)))
    (external : Atlas.RelativeJacobianBound (fun K _ _ => (data K).generatedJacobianData)) :
    Atlas.RelativeJacobianBound (fun K _ _ => (data K).jacobianData) := by
  have he :
      (fun (K : Type) [Field K] [NumberField K] => (data K).generatedJacobianData) =
      (fun (K : Type) [Field K] [NumberField K] => (data K).jacobianData) := by
    funext K hK hN
    exact (data K).generatedJacobianData_eq
      ((data K).height_eq_scalarHeight (generated K) (localSum K))
  rw [← he]
  exact @external

end Q473.Height
