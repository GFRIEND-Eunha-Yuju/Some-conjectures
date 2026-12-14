import Mathlib
import Q473.Group.Weights

/-!
# Orbits of joint weights under field automorphisms

Applying an automorphism to the coordinates of a common eigenvector gives a
vector for the conjugate weight whenever the matrix entries are fixed.
-/

namespace Q473.GroupTheory

variable {α ι k Ω : Type*} [Fintype α] [Field k] [Field Ω] [Algebra k Ω]
    (A : ι → Matrix α α Ω) (χ : ι → Ω) (v : α → Ω)
    (hA : ∀ (σ : Ω ≃ₐ[k] Ω) i a b, σ (A i a b) = A i a b)
    (hv : v ≠ 0) (heigen : ∀ i, (A i).mulVec v = χ i • v)

include hA hv heigen

/-- The weight orbit is finite and has at most as many elements as coordinates. -/
theorem weightOrbit_finite_and_natCard_le :
    (Set.range fun σ : Ω ≃ₐ[k] Ω => fun i => σ (χ i)).Finite ∧
      Nat.card (Set.range fun σ : Ω ≃ₐ[k] Ω => fun i => σ (χ i)) ≤ Fintype.card α := by
  classical
  have hex : ∀ ψ : Set.range (fun σ : Ω ≃ₐ[k] Ω => fun i => σ (χ i)),
      ∃ w : α → Ω, w ≠ 0 ∧ ∀ i, (A i).mulVec w = ψ.val i • w := by
    rintro ⟨_, σ, rfl⟩
    refine ⟨fun a => σ (v a), ?_, ?_⟩
    · intro hz
      apply hv
      funext a
      apply σ.injective
      rw [Pi.zero_apply, map_zero]
      exact congrFun hz a
    · intro i
      funext a
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        map_sum, map_mul, hA] using congrArg σ (congrFun (heigen i) a)
  choose w hw heigenw using hex
  have hind : LinearIndependent Ω w :=
    linearIndependent_of_joint_eigenvectors (fun i => (A i).mulVecLin)
      Subtype.val w Subtype.val_injective hw (fun i ψ => heigenw ψ i)
  refine ⟨Set.finite_coe_iff.mp hind.finite, ?_⟩
  simpa only [Nat.card, Cardinal.toNat_natCast, Module.finrank_pi] using
    Cardinal.toNat_le_toNat hind.cardinalMk_le_finrank Cardinal.natCast_lt_aleph0

/-- The numerical orbit bound, in the form used to bound the field of values. -/
theorem weightOrbit_natCard_le :
    Nat.card (Set.range fun σ : Ω ≃ₐ[k] Ω => fun i => σ (χ i)) ≤ Fintype.card α :=
  (weightOrbit_finite_and_natCard_le A χ v hA hv heigen).2

end Q473.GroupTheory
