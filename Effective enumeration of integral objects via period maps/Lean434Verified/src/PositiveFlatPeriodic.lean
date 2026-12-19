import PositiveCornerTube
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift

open OAI.NumberTheory.Transcendence.MumfordTate.Spec
namespace Positive
set_option maxHeartbeats 1500000

variable {r : Type} [DecidableEq r] [Fintype r] {E : Type*}
    (f : (r → ℂ) → E)
    (h : ∀ z, High 0 z → ∀ i : r, f (z + Pi.single i 1) = f z)
include h

theorem flat_periodic {z w : r → ℂ} (hz : High 0 z) (hw : High 0 w)
    (he : qexp z = qexp w) : f z = f w := by
  have high {x : r → ℂ} (hx : High 0 x) (i : r) (k : ℕ) :
      High 0 (x + Pi.single i k) := by
    intro j
    by_cases hj : j = i
    · simpa [hj] using hx i
    · simpa [hj] using hx j
  have step {x : r → ℂ} (hx : High 0 x) (i : r) (k : ℕ) :
      f (x + Pi.single i k) = f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Pi.single_add, ← add_assoc, h _ (high hx i k), ih]
  have shift (x : r → ℂ) (hx : High 0 x) (p : r → ℕ) :
      f (x + fun i => (p i : ℂ)) = f x := by
    rw [show (fun i => (p i : ℂ)) = ∑ i, Pi.single i (p i : ℂ) by ext; simp]
    induction (Finset.univ (α := r)) using Finset.induction_on generalizing x with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, ← add_assoc, ih _ (high hx i _), step hx]
  choose k hk using qexp_eq_iff.mp he
  rw [← shift z hz (fun i => (-k i).toNat), ← shift w hw (fun i => (k i).toNat)]
  apply congrArg f
  funext i
  rw [Pi.add_apply, Pi.add_apply, hk, add_assoc]
  congr 1
  exact_mod_cast (sub_eq_iff_eq_add.mp (Int.toNat_sub_toNat_neg _)).symm

theorem flat_periodic_descend :
    ∃ g : (r → ℂ) → E, ∀ z, High 0 z → f z = g (qexp z) := by
  classical
  let g (q : r → ℂ) : E :=
    if hq : ∃ z, High 0 z ∧ qexp z = q then f hq.choose else f 0
  refine ⟨g,fun z hz => ?_⟩
  have hq : ∃ w, High 0 w ∧ qexp w = qexp z := ⟨z,hz,rfl⟩
  unfold g
  rw [dif_pos hq]
  exact flat_periodic f h hz hq.choose_spec.1 hq.choose_spec.2.symm

#print axioms flat_periodic_descend
end Positive
