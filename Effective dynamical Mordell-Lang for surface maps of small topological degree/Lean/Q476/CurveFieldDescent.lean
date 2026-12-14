import Mathlib

/-! A common number field for the coefficients, the initial coordinate,
and the projected targets of an affine orbit. -/

namespace Q476.CurveFieldDescent

variable {K X : Type*} [Field K] [Algebra ℚ K]

/-- Use the finite extension as a number field even when the ambient
algebraic extension is infinite. -/
theorem numberField (E : IntermediateField ℚ K) (h : FiniteDimensional ℚ E) :
    NumberField E :=
  @NumberField.of_module_finite ℚ E _ _ _ E.toSubalgebra.algebra h

/-- Only the initial point and the specified targets need coordinates
in the finite extension. The value at infinity remains `none`. -/
theorem exists_descent [Algebra.IsAlgebraic ℚ K] (a b : K) (v : X → Option K)
    (Q : X) (targets : Finset X) :
    ∃ E : IntermediateField ℚ K, FiniteDimensional ℚ E ∧ a ∈ E ∧ b ∈ E ∧
      ∃ w : X → Option E, (w Q).map E.val = v Q ∧
        ∀ P ∈ targets, (w P).map E.val = v P := by
  classical
  let points : Set X := insert Q (targets : Set X)
  let generators : Set K := insert a (insert b ((fun P => (v P).getD 0) '' points))
  have finitePoints : points.Finite := targets.finite_toSet.insert Q
  have finiteGenerators : generators.Finite :=
    ((finitePoints.image (fun P => (v P).getD 0)).insert b).insert a
  have : Finite generators := finiteGenerators.to_subtype
  let E := IntermediateField.adjoin ℚ generators
  have finiteE : FiniteDimensional ℚ E :=
    IntermediateField.finiteDimensional_adjoin (S := generators)
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).isIntegral)
  have contains : generators ⊆ (E : Set K) := IntermediateField.subset_adjoin ℚ generators
  have coordinate (P : X) (hp : P ∈ points) : (v P).getD 0 ∈ E :=
    contains (Or.inr (Or.inr ⟨P, hp, rfl⟩))
  have lift (P : X) : ∃ z : Option E, P ∈ points → z.map E.val = v P := by
    by_cases hp : P ∈ points
    · have hc := coordinate P hp
      cases hv : v P with
      | none => exact ⟨none, fun _ => rfl⟩
      | some c =>
        rw [hv] at hc
        exact ⟨some ⟨c, hc⟩, fun _ => rfl⟩
    · exact ⟨none, fun h => (hp h).elim⟩
  choose w hw using lift
  exact ⟨E, finiteE, contains (Or.inl rfl), contains (Or.inr (Or.inl rfl)),
    w, hw Q (Or.inl rfl), fun P hp => hw P (Or.inr hp)⟩

end Q476.CurveFieldDescent
