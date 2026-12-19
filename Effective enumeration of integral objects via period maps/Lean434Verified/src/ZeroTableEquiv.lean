import ZeroTableAffine

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroTable

set_option synthInstance.maxSize 1800
set_option maxHeartbeats 2400000

theorem can_affine_equiv :
    Can (INPUT n : ℕ, INPUT m : ℕ,
      ALL (A : Type) [CommRing A] [Algebra qbar A]
        (P : Algebra.Presentation qbar A (Fin n) (Fin m)) [Finite (A →ₐ[qbar] qbar)],
      getE (List.ofFn P.relation) ⟶ₑ
      SOME (d : ℕ) (e : Fin d ≃ (A →ₐ[qbar] qbar)),
        getE d ∧ₑ getE (fun j i => e j (P.val i))) := by
  eff_intro n m A _ _ P _ h
  eff_obtain l hl := can_affine_table n m A P
  · eff
  · eff
  · eff
  choose φ hφ using fun j : Fin l.length => ((hl.2 (l.get j)).mp (l.get_mem j)).exists
  have hb : Function.Bijective φ := by
    constructor
    · intro i j hij
      apply List.nodup_iff_injective_get.mp hl.1
      rw [← hφ i, ← hφ j, hij]
    · intro ψ
      have hm : (fun i => ψ (P.val i)) ∈ l :=
        (hl.2 _).mpr ⟨ψ, rfl, fun _ ht => coords_injective P ht⟩
      obtain ⟨j, hj⟩ := List.mem_iff_get.mp hm
      exact ⟨j, coords_injective P ((hφ j).trans hj)⟩
  eff_use l.length
  eff_use Equiv.ofBijective φ hb
  eff_split
  · eff
  · eff_change getE (fun j i => φ j (P.val i))
    rw [show (fun j i => φ j (P.val i)) = l.get from funext hφ]
    eff

#print axioms can_affine_equiv
end ZeroTable
