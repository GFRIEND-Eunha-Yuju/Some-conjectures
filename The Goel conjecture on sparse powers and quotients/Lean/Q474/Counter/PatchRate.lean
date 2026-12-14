import Q474.Counter.PatchListing

open Q474.Geometry Q474.Arithmetic Q474.Decision Q474.Decision.FieldCode
open OAI.NumberTheory.Transcendence.Effective
open scoped Classical
namespace Q474.Counter

variable {K α : Type} [Field K] [NumberField K] [Fintype α] {n : ℕ}

def PatchRate (a : K) (rel : List Rational.Code) (g : α → K)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l : ℕ)
    (w : List FieldCode.Code × ℕ) : Prop :=
  (∃ xs, List.Forall₂ (Represents a) w.1 xs ∧ PatchListing g p xs) ∧
  familyGraphRate ((rel,w.1),l) = Part.some w.2 ∧ 0 < (1 : ℚ) / (w.2 : ℚ)

set_option maxHeartbeats 1800000 in
theorem effective_patch_rate :
    Can (ALL (α K : Type) [Fintype α] [Field K] [NumberField K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ
      INPUT (a : K) (rel : List Rational.Code) (g : α → K)
        (n : ℕ) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l : ℕ),
      ALL (_ : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
        (_ : IsIntegral ℤ a) (_ : Rational.Relation a rel) (hg : ∀ i, g i ≠ 0)
        (_ : ∀ b : α → ℤ, b ≠ 0 → Function.Injective (fun m : ℕ => (∏ j, g j ^ b j) ^ m))
        (_ : ∀ i, p i ≠ 0),
      FIND w : List FieldCode.Code × ℕ, PatchRate a rel g p l w) := by
  eff_intro' α K a rel g n p l hgen ha hr hg hind hp
  eff_obtain xs hx := effective_patchListing α K g n p
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_obtain ps hps := effective_patch_codes K a rel xs hgen hr
  · eff
  · eff
  · eff
  · eff
  obtain ⟨d,hd,hpos,_⟩ := patch_prime_cut hgen ha hr hps (RingEquiv.refl K) g hg hind p hp
    (fun i => hx.1 i (Finset.mem_univ i)) hx.2.1
    (fun i u => hx.2.2.1 i (Finset.mem_univ i) u.val u.property) hx.2.2.2
    l (timeBudget p) 1 Nat.zero_lt_one (timeBudget_correct p)
  eff_obtain b hb := can_graph_rate ((rel,ps),l) ⟨d,hd⟩
  · eff
  eff_use (ps,b)
  · eff
  have he : b = d := Part.some_inj.mp (hb.symm.trans hd)
  subst b
  exact ⟨⟨xs,hps,hx⟩,hd,hpos⟩

end Q474.Counter
