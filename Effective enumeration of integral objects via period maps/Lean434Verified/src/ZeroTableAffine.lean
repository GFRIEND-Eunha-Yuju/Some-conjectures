import ZeroTablePresentation
import ZeroTable

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace ZeroTable

set_option synthInstance.maxSize 1800
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 2800000

theorem can_affine_table :
    Can (INPUT n : ℕ, INPUT m : ℕ,
      ALL (A : Type) [CommRing A] [Algebra qbar A]
        (P : Algebra.Presentation qbar A (Fin n) (Fin m)) [Finite (A →ₐ[qbar] qbar)],
      getE (List.ofFn P.relation) ⟶ₑ
      FIND l : List (Fin n → qbar), l.Nodup ∧
        ∀ x, x ∈ l ↔ ∃! φ : A →ₐ[qbar] qbar, (fun i => φ (P.val i)) = x) := by
  eff_intro n m A _ _ P _ h
  eff_obtain l hl := can_zero_table n (List.ofFn P.relation) (finite_coords P)
  · eff
  · eff
  eff_use l
  · eff
  refine ⟨hl.1, fun x => ?_⟩
  rw [hl.2 x, relations_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, hφ, fun ψ hψ => coords_injective P (hψ.trans hφ.symm)⟩
  · exact ExistsUnique.exists

#print axioms can_affine_table
end ZeroTable
