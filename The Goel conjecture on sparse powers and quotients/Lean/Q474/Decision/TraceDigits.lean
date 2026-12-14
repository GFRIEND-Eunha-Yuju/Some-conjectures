import Q474.Decision.TraceBox
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.Field.Basic

namespace Q474.Decision.FieldCode

def digit (B : ℕ) (z : ℤ) : ℕ := (z + (B : ℤ)).toNat

theorem digit_le {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) : digit B z ≤ 2 * B := by
  unfold digit
  omega

variable {K : Type*} [Field K]

theorem digit_val {B : ℕ} {z : ℤ} (hz : z.natAbs ≤ B) :
    (digit B z : K) - (B : K) = (z : K) := by
  have he : (digit B z : ℤ) - (B : ℤ) = z := by unfold digit; omega
  simpa only [Int.cast_sub, Int.cast_natCast] using congrArg (fun t : ℤ => (t : K)) he

theorem trace_digits_sum {n B : ℕ} (basis : Fin n → K) (t : Fin n → ℤ)
    (ht : ∀ i, (t i).natAbs ≤ B) :
    (((List.ofFn basis).zip (List.ofFn fun i => digit B (t i))).map
      (fun p => ((p.2 : K) - (B : K)) * p.1)).sum =
      ∑ i, (t i : K) * basis i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.ofFn_succ, List.zip_cons_cons,
      List.map_cons, List.sum_cons]
    exact congrArg₂ (· + ·)
      (congrArg (fun c : K => c * basis 0) (digit_val (ht 0)))
      (ih (fun i => basis i.succ) (fun i => t i.succ) (fun i => ht i.succ))

theorem trace_digits {n B : ℕ} (basis : Fin n → K) (t : Fin n → ℤ)
    (ht : ∀ i, (t i).natAbs ≤ B) :
    ∃ js ∈ box B n, (((List.ofFn basis).zip js).map
      (fun p => ((p.2 : K) - (B : K)) * p.1)).sum =
      ∑ i, (t i : K) * basis i := by
  refine ⟨List.ofFn (fun i => digit B (t i)), (mem_box _).mpr
    ⟨List.length_ofFn, ?_⟩, trace_digits_sum basis t ht⟩
  intro j hj
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hj
  exact digit_le (ht i)

end Q474.Decision.FieldCode
