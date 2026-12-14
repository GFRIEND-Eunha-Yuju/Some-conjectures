import Q474.Geometry.BiratCoordinates
import Q474.Geometry.OpenModel
import Q474.Geometry.LogBig

/-! The resolution used for the exceptional-set descent is of log general
type. Its marked divisor is only the inverse image of the exterior. -/

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K : Type} [Field K] [CharZero K] {X Y : Scheme.{0}} [IsIntegral X]
  {κ : Type} [Fintype κ]

attribute [local instance] IsProjective.isProper

set_option maxHeartbeats 2000000 in
theorem resolving_log_big (π : X ⟶ Sp K) (p : Y ⟶ X)
    (T : Set X) (hr : Resolves π Tᶜ p)
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn T (f i))
    (hu : ∀ i x, x ∈ T → IsUnit (f i x)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    NoEulerDirection (genericEquations K (fun i => X.atGen (f i))) →
    Big (logCanonical (p ≫ π) (p ⁻¹' Tᶜ)) := by
  have := hr.integral
  have := hr.projective
  have := hr.snc.smooth
  have : CharZero Y.Fn := charZero_of_injective_ringHom (p ≫ π).spFn.injective
  let _ := π.spFn.toAlgebra
  let _ := (p ≫ π).spFn.toAlgebra
  intro hgen hrig
  obtain ⟨hf', hu', hgen', heq⟩ := biratCoordinates π p hr.birat f hf hu hgen
  obtain ⟨n, hdim⟩ := constRdim (p ≫ π)
  have hs : SNCN (p ≫ π) (p ⁻¹' Tᶜ) n := ⟨hr.snc, hr.snc.smooth, hdim⟩
  refine log_big_of_noEulerDirection (p ≫ π) hs (fun i => p.rawMap (f i))
    ?_ ?_ hgen' ?_
  · simpa only [Set.preimage_compl, compl_compl] using hf'
  · intro i y hy
    exact hu' i y (not_not.mp hy)
  · rw [heq]
    exact hrig

set_option maxHeartbeats 2000000 in
/-- For every closed exceptional set supplied upstairs, produce a proper
closed subset downstairs; all points outside it lift uniquely off both
the boundary and that exceptional set. -/
theorem exists_big_open_model (π : X ⟶ Sp K) [IsProjective π]
    (T : X.Opens) (ht : (T : Set X).Nonempty)
    (f : κ → X.Raw) (hf : ∀ i, X.RegOn T (f i))
    (hu : ∀ i x, x ∈ T → IsUnit (f i x)) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i => X.atGen (f i)) = ⊤ →
    NoEulerDirection (genericEquations K (fun i => X.atGen (f i))) →
    ∃ (Y : Scheme.{0}) (p : Y ⟶ X),
      Resolves π (T : Set X)ᶜ p ∧ IsProjective p ∧
      Big (logCanonical (p ≫ π) (p ⁻¹' (T : Set X)ᶜ)) ∧
      ∀ E : Set Y, IsClosed E → E ≠ Set.univ →
        ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ ¬ (T : Set X) ⊆ Z ∧
          ∀ (S : Scheme.{0}) (z : S ⟶ X), Set.range z ⊆ Zᶜ →
            ∃! w : S ⟶ Y, w ≫ p = z ∧ ∀ a : S, w a ∉ E ∪ p ⁻¹' (T : Set X)ᶜ := by
  let _ := π.spFn.toAlgebra
  intro hgen hrig
  obtain ⟨Y, p, hr, hp, _, lift⟩ := openModel π T ht
  refine ⟨Y, p, hr, hp, resolving_log_big π p T hr f hf hu hgen hrig, ?_⟩
  intro E hc hne
  exact ⟨_, lift E hc hne⟩

end Q474.Geometry
