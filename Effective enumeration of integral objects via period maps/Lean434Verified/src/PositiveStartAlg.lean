import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Tower

namespace Positive
open MvPolynomial

variable {R U : Type} [CommRing R] [CommRing U] [Algebra R U]
    {k m : ℕ} (Q : Algebra.Presentation R U (Fin k) (Fin m))

theorem start_inj (F : Type) [Field F] [Algebra R F] :
    Function.Injective (fun φ : U →ₐ[R] F => fun i => φ (Q.val i)) := by
  intro φ ψ h
  change (fun i => φ (Q.val i)) = (fun i => ψ (Q.val i)) at h
  ext a
  obtain ⟨p, rfl⟩ := Q.aeval_val_surjective a
  rw [comp_aeval_apply, comp_aeval_apply, h]

theorem start_relations_iff {F : Type} [Field F] [Algebra R F] (x : Fin k → F) :
    (∀ j, aeval x (MvPolynomial.map (algebraMap R F) (Q.relation j)) = 0) ↔
      ∃ φ : U →ₐ[R] F, (fun i => φ (Q.val i)) = x := by
  simp only [aeval_map_algebraMap]
  constructor
  · intro hx
    have hk : RingHom.ker (aeval (R := R) Q.val).toRingHom ≤
        RingHom.ker (aeval (R := R) x).toRingHom := by
      change RingHom.ker (aeval (R := R) Q.val) ≤ RingHom.ker (aeval (R := R) x)
      rw [← Q.ker_eq_ker_aeval_val, ← Q.span_range_relation_eq_ker]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hx j
    refine ⟨AlgHom.liftOfSurjective _ Q.aeval_val_surjective (aeval x) hk, ?_⟩
    funext i
    have h := AlgHom.liftOfSurjective_apply _ Q.aeval_val_surjective (aeval x) hk (X i)
    simpa using h
  · rintro ⟨φ, rfl⟩ j
    rw [← comp_aeval_apply, Q.aeval_val_relation, map_zero]

end Positive
