import Q472Search.Integer

namespace Q472Search

set_option maxHeartbeats 400000

private theorem closed_nat (f : ℕ × ℕ → ℕ) (hf : Computable f) :
    Computable (fun p : ℕ × ℕ × ℕ =>
      (Nat.rec (motive := fun _ => ℕ) 0 (fun k s => s + f (k,p.2.1)) (p.1 + 1))
        * (1 + p.2.2 + p.1)) := by
  have step : Computable₂ (fun (p : ℕ × ℕ × ℕ) (z : ℕ × ℕ) => z.2 + f (z.1, p.2.1)) := by
    apply Computable₂.mk
    exact Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hf.comp ((Computable.fst.comp Computable.snd).pair
        (Computable.fst.comp (Computable.snd.comp Computable.fst))))
  have factor : Computable (fun p : ℕ × ℕ × ℕ => 1 + p.2.2 + p.1) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (Computable.const 1) (Computable.snd.comp Computable.snd))
      Computable.fst
  have h₁ : Computable (fun p : ℕ × ℕ × ℕ => Nat.succ p.1) :=
    Computable.succ.comp Computable.fst
  exact Primrec.nat_mul.to_comp.comp (Computable.nat_rec h₁ (Computable.const 0) step) factor

theorem envelope_computable :
    Computable (fun p : ℕ × ℕ × ℕ => envelope p.1 p.2.1 p.2.2) :=
  closed_nat bound bound_computable

end Q472Search
