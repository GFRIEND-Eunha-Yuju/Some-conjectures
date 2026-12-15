import Mathlib.RingTheory.Extension.Presentation.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace ZeroTable
open MvPolynomial
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {n m : ℕ}
    (P : Algebra.Presentation K A (Fin n) (Fin m))

theorem coords_injective :
    Function.Injective (fun φ : A →ₐ[K] K => fun i => φ (P.val i)) := by
  intro φ ψ h
  change (fun i => φ (P.val i)) = (fun i => ψ (P.val i)) at h
  ext a
  obtain ⟨p, rfl⟩ := P.aeval_val_surjective a
  rw [comp_aeval_apply, comp_aeval_apply, h]

theorem relations_iff (x : Fin n → K) :
    (∀ p ∈ List.ofFn P.relation, aeval x p = 0) ↔
      ∃ φ : A →ₐ[K] K, (fun i => φ (P.val i)) = x := by
  constructor
  · intro hx
    have hk : RingHom.ker (aeval (R := K) P.val).toRingHom ≤
        RingHom.ker (aeval (R := K) x).toRingHom := by
      change RingHom.ker (aeval (R := K) P.val) ≤ RingHom.ker (aeval (R := K) x)
      rw [← P.ker_eq_ker_aeval_val, ← P.span_range_relation_eq_ker]
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact hx _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    refine ⟨AlgHom.liftOfSurjective _ P.aeval_val_surjective (aeval x) hk, ?_⟩
    funext i
    have h := AlgHom.liftOfSurjective_apply _ P.aeval_val_surjective (aeval x) hk (X i)
    simpa using h
  · rintro ⟨φ, rfl⟩ p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    rw [← comp_aeval_apply, P.aeval_val_relation, map_zero]

theorem finite_coords [Finite (A →ₐ[K] K)] :
    {x : Fin n → K | ∀ p ∈ List.ofFn P.relation, aeval x p = 0}.Finite := by
  apply (Set.finite_range (fun φ : A →ₐ[K] K => fun i => φ (P.val i))).subset
  exact fun x hx => (relations_iff P x).mp hx

#print axioms coords_injective
#print axioms relations_iff
#print axioms finite_coords
end ZeroTable

