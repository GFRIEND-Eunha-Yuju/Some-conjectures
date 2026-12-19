import GenusAllRank40
import GenusActiveFree40

open Filter OAI.NumberTheory.Transcendence.Analytic
set_option autoImplicit false

namespace Positive.Active.Deng.BoundaryMetric
open PolyDisc Higgs.Plucker.BaseGauge
open private Positive.Active.SelectedFrame.Restriction.slow_logs_on_box from DengBoundaryMetricFrame

/-- Absorb the logarithmic loss using only part of the gap between `b` and `1`. -/
theorem log_margin {n : ℕ} (A : Finset (Fin n)) {X : Type} {l : Filter X} {t : X → Cn n}
    {s : ℝ} (ht : ∀ᶠ x in l, t x ∈ sncSubbox A s) {b : ℝ} (hb : b < 1)
    {C : ℝ} (hC : 0 < C) (d : ℕ) :
    ∃ (B α : ℝ), 0 < B ∧ α < 1 ∧ ∀ᶠ x in l,
      C * logs A (t x) ^ d / (∏ i ∈ A, ‖t x i‖) ^ b ≤ B * (∏ i ∈ A, ‖t x i‖) ^ (-α) := by
  obtain ⟨α, hba, ha⟩ := exists_between hb
  have hbox : ∀ᶠ x in l, t x ∈ sncBox A (s + 1) :=
    ht.mono fun _ hx i ↦ ⟨(hx i).1.trans_lt (lt_add_one s), (hx i).2⟩
  obtain ⟨B, hB, hlog⟩ := Positive.Active.SelectedFrame.Restriction.slow_logs_on_box (t := t) hbox hC d
    (α - b) (sub_pos.mpr hba)
  refine ⟨B, α, hB, ha, ?_⟩
  filter_upwards [ht, hlog] with x hx hbound
  have hp : 0 < ∏ i ∈ A, ‖t x i‖ :=
    Finset.prod_pos fun i hi ↦ norm_pos_iff.mpr ((hx i).2 hi)
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hp b), mul_assoc B, ← Real.rpow_add hp,
    show -α + b = -(α - b) by ring]
  exact hbound

end Positive.Active.Deng.BoundaryMetric
