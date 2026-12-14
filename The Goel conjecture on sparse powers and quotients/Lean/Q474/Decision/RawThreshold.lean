import Q474.Threshold
import Q474.Decision.FiniteCode

namespace Q474.Decision

/-- The threshold uses only natural-number arithmetic on the two scaled inputs. -/
theorem cutoff_primrec : Primrec₂ cutoff := by
  have hb : Primrec (fun z : ℕ × ℕ => 4 * z.1) :=
    Primrec.nat_mul.comp (Primrec.const 4) Primrec.fst
  have hc : Primrec (fun z : ℕ × ℕ => 2 * z.2) :=
    Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd
  change Primrec₂ (fun b c : ℕ => max ((4 * b) ^ 2) (2 * c))
  simp only [pow_two]
  exact Primrec₂.mk (Primrec.nat_max.comp (Primrec.nat_mul.comp hb hb) hc)

theorem cutoff_computable : Computable₂ cutoff := cutoff_primrec.to_comp

variable {α : Type*} [Primcodable α] {w : α → ℕ}
  {f test : α → ℕ → Bool} {b c : α → ℕ → ℕ}

/-- The local cut is exclusive, while the last possible index is inclusive. -/
theorem cutoff_succ_computable (hb : Computable₂ b) (hc : Computable₂ c) :
    Computable₂ (fun x r => cutoff (b x r) (c x r) + 1) :=
  Computable.succ.comp₂ (cutoff_computable.comp₂ hb hc)

theorem finiteThresholdOfCutoff_computable (hw : Computable w) (hf : Computable₂ f)
    (hb : Computable₂ b) (hc : Computable₂ c) :
    Computable (fun x => finiteThreshold (w x) (f x)
      (fun r => cutoff (b x r) (c x r) + 1)) :=
  finiteThreshold_computable hw hf (cutoff_succ_computable hb hc)

theorem finiteCodeOfCutoff_computable (hw : Computable w) (hf : Computable₂ f)
    (hb : Computable₂ b) (hc : Computable₂ c) (ht : Computable₂ test) :
    Computable (fun x => finiteCode (w x)
      (finiteThreshold (w x) (f x) (fun r => cutoff (b x r) (c x r) + 1))
      (f x) (test x)) :=
  finiteCodeOfCuts_computable hw hf (cutoff_succ_computable hb hc) ht

/-- A hit satisfying the logarithmic upper bound lies below the exclusive cut. -/
theorem lt_cutoff_succ_of_log_bound {b c m : ℕ}
    (h : (m : ℝ) ≤ (b : ℝ) * Real.log m + c) : m < cutoff b c + 1 :=
  Nat.lt_succ_of_le (Nat.le_of_not_gt fun hlt => (cutoff_spec b c m hlt).not_ge h)

end Q474.Decision
