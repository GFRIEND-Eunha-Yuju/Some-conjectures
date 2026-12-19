import PositiveFlatSection

open Filter Topology
namespace Positive
set_option maxHeartbeats 2000000

abbrev MixedTube {r : Type} (J : Set r) :=
  {z : r → ℂ // ∀ i, (i ∈ J → 0 < (z i).im) ∧ (i ∉ J → ‖z i‖ < 1)}

abbrev MixedBase {r : Type} [Fintype r] (J : Set r) :=
  {q : r → ℂ // ‖q‖ < 1 ∧ ∀ i ∈ J, q i ≠ 0}

variable {r : Type} (J : Set r)

theorem mixed_tube_convex : Convex ℝ
    {z : r → ℂ | ∀ i, (i ∈ J → 0 < (z i).im) ∧ (i ∉ J → ‖z i‖ < 1)} := by
  intro x hx y hy a b ha hb hab i
  constructor
  · intro hi
    have hx' := (hx i).1 hi
    have hy' := (hy i).1 hi
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, ← Complex.coe_smul, smul_eq_mul,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rcases ha.eq_or_lt with h | h
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx'.le) (mul_pos hb' hy')
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
  · intro hi
    have hx' : x i ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using ((hx i).2 hi)
    have hy' : y i ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using ((hy i).2 hi)
    simpa [Metric.mem_ball] using ((convex_ball (0 : ℂ) 1) hx' hy' ha hb hab)

instance mixed_tube_contractible : ContractibleSpace (MixedTube J) := by
  classical
  apply (mixed_tube_convex J).contractibleSpace
  refine ⟨fun i => if i ∈ J then Complex.I else 0, ?_⟩
  intro i
  by_cases hi : i ∈ J <;> simp [hi]

theorem mixed_tube_simplyConnected : SimplyConnectedSpace (MixedTube J) := inferInstance

variable [Fintype r]

theorem mixed_tube_open : IsOpen
    {z : r → ℂ | ∀ i, (i ∈ J → 0 < (z i).im) ∧ (i ∉ J → ‖z i‖ < 1)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  apply eventually_all.mpr
  intro i
  by_cases hi : i ∈ J
  · filter_upwards [(Complex.continuous_im.comp (continuous_apply i)).continuousAt.eventually
      (lt_mem_nhds ((hz i).1 hi))] with w hw
    exact ⟨fun _ => hw, fun h => (h hi).elim⟩
  · filter_upwards [(continuous_apply i).continuousAt.norm.eventually
      (gt_mem_nhds ((hz i).2 hi))] with w hw
    exact ⟨fun h => (hi h).elim, fun _ => hw⟩

theorem mixed_base_open : IsOpen {q : r → ℂ | ‖q‖ < 1 ∧ ∀ i ∈ J, q i ≠ 0} := by
  have ho : IsOpen {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} := by
    rw [show {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} = ⋂ i : J, {q : r → ℂ | q i.val ≠ 0}
      by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i.val) continuous_const
  exact (isOpen_lt continuous_norm continuous_const).inter ho

instance mixed_tube_locallyPathConnected : LocallyPathConnectedSpace (MixedTube J) :=
  (mixed_tube_convex J).locallyPathConnectedSpace

instance mixed_base_locallyPathConnected : LocallyPathConnectedSpace (MixedBase J) :=
  (mixed_base_open J).locallyPathConnectedSpace

#print axioms mixed_tube_simplyConnected
#print axioms mixed_tube_open
#print axioms mixed_base_open
end Positive

