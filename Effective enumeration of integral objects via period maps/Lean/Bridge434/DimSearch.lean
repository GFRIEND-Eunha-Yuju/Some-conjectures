import Mathlib

namespace Q478.External

theorem firstNat_computable {A : Type} [Primcodable A] (bound : A → ℕ)
    (test : A → ℕ → Bool) (hb : Computable bound) (ht : Computable₂ test) :
    Computable (fun a => ((List.range (bound a + 1)).find? (test a)).getD 0) := by
  let step := fun a : A => fun t : ℕ × Option ℕ =>
    Option.casesOn (motive := fun _ => Option ℕ) t.2
      (cond (test a t.1) (some t.1) none) (fun i => some i)
  have hs : Computable₂ step := by
    have hi : Computable (fun z : A × (ℕ × Option ℕ) => z.2.1) :=
      Computable.fst.comp Computable.snd
    exact .mk (Computable.option_casesOn (Computable.snd.comp Computable.snd)
      (Computable.cond (ht.comp Computable.fst hi)
        (Computable.option_some.comp hi) (Computable.const none))
      (.mk (Computable.option_some.comp Computable.snd)))
  have hn : Computable (fun a => bound a + 1) := Computable.succ.comp hb
  have hf : Computable (fun a => (List.range (bound a + 1)).find? (test a)) := by
    refine (Computable.nat_rec hn (Computable.const (none : Option ℕ)) hs).of_eq ?_
    intro a
    induction bound a + 1 with
    | zero => rfl
    | succ n ih =>
      simp only [ih, List.range_succ, List.find?_append]
      cases (List.range n).find? (test a) <;>
        cases h : test a n <;> simp [step, h]
  exact hf.option_getD (Computable.const 0)

theorem firstNat_correct (b n : ℕ) (t : ℕ → Bool) (hn : n ≤ b)
    (ht : ∀ j : ℕ, t j = true ↔ n ≤ j) :
    ((List.range (b+1)).find? t).getD 0 = n := by
  have h : (List.range (b+1)).find? t = some n := by
    induction b, hn using Nat.le_induction with
    | base =>
      have hnone : (List.range n).find? t = none := by
        apply List.find?_eq_none.mpr
        intro j hj
        have hlt := List.mem_range.mp hj
        simp [ht, Nat.not_le.mpr hlt]
      rw [List.range_succ, List.find?_append, hnone]
      simp [(ht n).mpr le_rfl]
    | succ b _ ih =>
      rw [List.range_succ, List.find?_append, ih]
      rfl
  rw [h]
  rfl

end Q478.External
