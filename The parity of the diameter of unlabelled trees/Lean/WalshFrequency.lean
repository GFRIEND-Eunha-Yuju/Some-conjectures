import Mathlib

namespace Walsh
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type}

/-- Push a uniform finite sample forward to a countable set of labels. -/
def frequency (S : Finset X) (g : X → Y) (y : Y) : ℝ :=
  ((S.filter (fun x => g x = y)).card:ℝ) / (S.card:ℝ)

theorem frequency_nonneg (S : Finset X) (g : X → Y) (y : Y) :
    0 ≤ frequency S g y := by unfold frequency; positivity

theorem frequency_mass (S : Finset X) (g : X → Y) (h : S.Nonempty) :
    HasSum (frequency S g) 1 := by
  have ht : HasSum (fun y => ∑ x ∈ S, if g x = y then (1:ℝ) else 0)
      (∑ _ ∈ S, (1:ℝ)) := by
    apply hasSum_sum
    intro x _
    simpa only [eq_comm] using (hasSum_ite_eq (g x) (1:ℝ))
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  have h' := ht.div_const (S.card:ℝ)
  unfold frequency
  simpa only [← sum_filter, sum_const, nsmul_eq_mul, mul_one, div_self hcard] using h'

end
end Walsh
