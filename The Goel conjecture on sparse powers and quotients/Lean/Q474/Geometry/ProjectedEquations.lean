import Q474.Geometry.MinimalDescent
import Q474.Geometry.QuotientStabilizer
import Mathlib.LinearAlgebra.StdBasis

/-! Minimal equations and finite stabilizers on the projected torus. -/

namespace Q474.Geometry

variable {K α κ ι : Type*} [Field K] [Fintype α] [Fintype κ]
  {L : Submodule ℤ (α → ℤ)} (e : L ≃ₗ[ℤ] (κ → ℤ))

/-- Evaluate the characters of the new coordinates at the original point. -/
noncomputable def projectTorusPoint (x : α → Kˣ) : κ → Kˣ :=
  fun i => (pointOnWeights x (e.symm (Pi.basisFun ℤ κ i)).val).toMul

theorem projectTorusPoint_weights (x : α → Kˣ) (u : κ → ℤ) :
    pointOnWeights (projectTorusPoint e x) u = pointOnWeights x (e.symm u).val := by
  classical
  have he : pointOnWeights (projectTorusPoint e x) =
      (pointOnWeights x).comp (L.subtype.comp e.symm.toLinearMap) := by
    apply (Pi.basisFun ℤ κ).ext
    intro i
    have hcoord : Pi.basisFun ℤ κ i = fun j => if j = i then 1 else 0 := by
      funext j
      by_cases h : j = i
      · subst j
        simp
      · simp [h]
    exact (congrArg (pointOnWeights (projectTorusPoint e x)) hcoord).trans
      (pointOnWeights_coordinate (projectTorusPoint e x) i)
  exact DFunLike.congr_fun he u

theorem restoreWeight_character (x : α → Kˣ) (a : α → ℤ) (u : κ → ℤ) :
    torusCharacter x (restoreWeight L e a u) =
      torusCharacter x a * torusCharacter (projectTorusPoint e x) u := by
  rw [← pointOnWeights_value, ← pointOnWeights_value x a,
    ← pointOnWeights_value (projectTorusPoint e x) u, projectTorusPoint_weights]
  change ((pointOnWeights x ((e.symm u).val + a)).toMul : K) = _
  rw [map_add, toMul_add, Units.val_mul, mul_comm]

/-- Equation after restoring the anchor equals the original monomial times
the normalized equation evaluated on the projected point. -/
theorem restoreWeight_evaluation (x : α → Kˣ) (a : α → ℤ) (q : (κ → ℤ) →₀ K) :
    Finsupp.linearCombination K (torusCharacter x)
      (Finsupp.embDomain (restoreWeight L e a) q) =
    torusCharacter x a * Finsupp.linearCombination K
      (torusCharacter (projectTorusPoint e x)) q := by
  rw [Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply]
  simp only [Finsupp.sum, Function.comp_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [restoreWeight_character, mul_left_comm]

/-- All Laurent equations on the image of the original zero set. -/
def projectedEquations (I : Submodule K ((α → ℤ) →₀ K)) :
    Submodule K ((κ → ℤ) →₀ K) where
  carrier := {q | ∀ x ∈ torusZeros I, Finsupp.linearCombination K
    (torusCharacter (projectTorusPoint e x)) q = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro p q hp hq x hx
    rw [map_add, hp x hx, hq x hx, add_zero]
  smul_mem' := by
    intro c p hp x hx
    rw [map_smul, hp x hx, smul_zero]

theorem projectedEquations_vanishing (I : Submodule K ((α → ℤ) →₀ K)) :
    torusVanishingSpace (projectedEquations e I) = projectedEquations e I := by
  apply le_antisymm
  · intro q hq x hx
    exact hq (projectTorusPoint e x) (fun _ hp => hp x hx)
  · intro q hq y hy
    exact hy q hq

theorem restored_vanishing_iff (I : Submodule K ((α → ℤ) →₀ K))
    (a : α → ℤ) (q : (κ → ℤ) →₀ K) :
    Finsupp.embDomain (restoreWeight L e a) q ∈ torusVanishingSpace I ↔
      q ∈ torusVanishingSpace (projectedEquations e I) := by
  rw [projectedEquations_vanishing]
  constructor
  · intro h x hx
    have ht := h x hx
    rw [restoreWeight_evaluation] at ht
    have hn : torusCharacter x a ≠ 0 := by
      rw [← pointOnWeights_value]
      exact Units.ne_zero _
    exact (mul_eq_zero.mp ht).resolve_left hn
  · intro h x hx
    rw [restoreWeight_evaluation, h x hx, mul_zero]

/-- With minimal supports upstairs, the projected zero locus has finite
stabilizer. No minimality or rank hypothesis on the projection is needed. -/
theorem projected_stabilizer_finite
    (I : Submodule K ((α → ℤ) →₀ K)) (P : ι → ((α → ℤ) →₀ K))
    (hP : ∀ i, MinimalSupport (torusVanishingSpace I) (P i))
    (E : characterSaturation (supportDifferenceLattice (fun i => (P i).support))
      ≃ₗ[ℤ] (κ → ℤ)) :
    (torusStabilizer (projectedEquations E I)).Finite := by
  classical
  have hn (i : ι) : (P i).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun h => (hP i).2.1 (Finsupp.support_eq_empty.mp h)
  let a : ∀ i, ↥(P i).support := fun i => ⟨(hn i).choose, (hn i).choose_spec⟩
  obtain ⟨Q, hQ, _, hfull⟩ := descend_minimal_family (torusVanishingSpace I)
    (torusVanishingSpace (projectedEquations E I)) P hP a E
    (fun i => restored_vanishing_iff E I (a i).val)
  exact torusStabilizer_finite_of_minimal_supports _ Q hQ hfull

end Q474.Geometry
