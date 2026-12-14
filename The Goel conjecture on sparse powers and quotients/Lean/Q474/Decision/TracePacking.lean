import Q474.Decision.TraceCoordinates
import Q474.Decision.TraceDigits
import Q474.Decision.TraceBudget
import Mathlib.Data.Fintype.Pi

namespace Q474.Decision.FieldCode

def packingSize (n A Y D : ℕ) : ℕ := (2 * (n * D * Y * A ^ n) + 1) ^ n

theorem packingSize_primrec :
    Primrec (fun z : ℕ × ℕ × ℕ × ℕ => packingSize z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have hn : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.1) := Primrec.fst
  have ht : Primrec (fun z : ℕ × ℕ × ℕ × ℕ => z.2.2) := Primrec.snd.comp Primrec.snd
  have hp := Rational.pow_nat_primrec.comp (Primrec.fst.comp Primrec.snd) hn
  have hm := Primrec.nat_mul.comp (Primrec.nat_mul.comp hn (Primrec.snd.comp ht))
    (Primrec.fst.comp ht)
  exact Rational.pow_nat_primrec.comp (Primrec.succ.comp
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_mul.comp hm hp))) hn

theorem packing_bound {K ι : Type*} [Field K] [NumberField K] [Fintype ι]
    (a : K) (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (A Y D : ℕ) (hA : 1 ≤ A) (hY : 1 ≤ Y) (hD : 0 < D)
    (ha : IsIntegral ℤ a) (haB : ∀ σ : K →+* ℂ, ‖σ a‖ ≤ (A : ℝ))
    (f : ι → K) (hf : Function.Injective f)
    (hint : ∀ i, IsIntegral ℤ ((D : K) * f i))
    (hB : ∀ i, ∀ σ : K →+* ℂ, ‖σ (f i)‖ ≤ (Y : ℝ)) :
    Fintype.card ι ≤ packingSize (minpoly ℚ a).natDegree A Y D := by
  classical
  let n := (minpoly ℚ a).natDegree
  let B := n * D * Y * A ^ n
  choose t ht he using fun i => trace_root_box a hgen A Y D hA hY hD ha (f i)
    (hint i) haB (hB i) Nat.zero_lt_one (pow_one (f i))
  let enc : ι → Fin n → Fin (2 * B + 1) :=
    fun i j => ⟨digit B (t i j), Nat.lt_succ_of_le (digit_le (ht i j))⟩
  have hi : Function.Injective enc := by
    intro i j h
    apply hf
    rw [he i, he j]
    have hc (k : Fin n) : (t i k : K) = (t j k : K) := by
      have hv : digit B (t i k) = digit B (t j k) :=
        congrArg Fin.val (congrFun h k)
      rw [← digit_val (ht i k), ← digit_val (ht j k), hv]
    simp_rw [hc]
  simpa only [Fintype.card_fun, Fintype.card_fin, packingSize, B, n] using
    Fintype.card_le_of_injective enc hi

end Q474.Decision.FieldCode
