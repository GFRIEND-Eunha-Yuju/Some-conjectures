module

public import OAI.NumberTheory.EffectiveVojta.Transfer.NumberFieldJacobian

/-!
Two logarithmic charts control the height of a determinant.  The chart
of determinant one supplies the zero in the positive part of the logarithm.
-/

@[expose] public section
noncomputable section

namespace Q472Jac

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry (dlog)
open ManySortedModel Transfer Module

universe u

variable {C : Type u} {M : ManySortedModel C} {F : Fam C}
variable [∀ c, Field (F c)] [∀ c, NumberField (F c)] [M.Basic] [M.NumberFieldTheory F]

private lemma minor_mean_penalty {H : M.R} (hH : 0 ≤ H)
    {I : Type} [Fintype I] (x : I → M.ty F)
    (hx : ∀ i, Minor H (M.mean (M.hit (x i)))) :
    Minor H (M.mean (penalty x)) := by
  have hsum : Minor H (M.mean (∑ i, M.hit (x i))) := by
    rw [mean_sum]
    exact Minor.sum hH (fun i _ => hx i)
  refine hsum.of_le (M.mean_mono (Cost.le_iff.mpr fun v => ?_))
  rw [penalty, Cost.fold_sup_apply, Cost.zero_apply, Cost.sum_apply]
  have hnonneg (i : I) : 0 ≤ M.hit (x i) v := Cost.nonneg_iff.mp (M.hit_nonneg (x i)) v
  exact (Finset.fold_max_le _).2 ⟨Finset.sum_nonneg (fun i _ => hnonneg i),
    fun i hi => Finset.single_le_sum (fun j _ => hnonneg j) hi⟩

private lemma height_le_gain_add_penalties {I : Type} [Fintype I]
    (J : Bool → M.ty F) (z : Bool → I → M.ty F) (hJ : J false = 1) :
    M.height (J true) ≤ M.mean (gain J z) +
      (M.mean (penalty (z false)) + M.mean (penalty (z true))) := by
  have bound (a : Bool) : M.logAbs (J a) ≤ gain J z + penalty (z a) := by
    apply sub_le_iff_le_add.mp
    exact Finset.le_sup' (fun b => M.logAbs (J b) - penalty (z b)) (Finset.mem_univ a)
  rw [height_eq_mean, ← mean_add, ← mean_add]
  apply M.mean_mono
  refine sup_le ((bound true).trans (add_le_add le_rfl
    (le_add_of_nonneg_left (penalty_nonneg (z false))))) ?_
  have hzero := bound false
  rw [hJ, logAbs_one] at hzero
  exact hzero.trans (add_le_add le_rfl (le_add_of_nonneg_right (penalty_nonneg (z true))))

/-- The number-field Jacobian bound for the two charts with determinants
one and `c` makes the height of `c` minor on the given scale. -/
theorem minor_height_of_two_charts
    (hJac : Transfer.NumberFieldJacobianBound M F)
    (hdeg : ∃ n : ℕ, M.degree F ≤ n) {H : M.R} (hH : Unlimited H)
    (hd : Minor H (M.disc F))
    {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]
    (ev : K →+* M.ty F) (hht : ∀ x, Modest H (M.height (ev x)))
    {I : Type} [Fintype I] [DecidableEq I] (b : Module.Basis I K Ω[K⁄ℚ])
    (x y : I → K) (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (hxhit : ∀ i, Minor H (M.mean (M.hit (ev (x i)))))
    (hyhit : ∀ i, Minor H (M.mean (M.hit (ev (y i)))))
    {c : K} (hdetx : b.det (fun i => dlog ℚ (x i)) = 1)
    (hdety : b.det (fun i => dlog ℚ (y i)) = c) (hc : c ≠ 0) :
    Minor H (M.height (ev c)) := by
  let charts : Bool → I → K := fun a => if a then y else x
  let J : Bool → K := fun a => if a then c else 1
  have hcharts : ∀ a i, charts a i ≠ 0 := by
    intro a
    cases a
    · exact hx
    · exact hy
  have hdet : ∀ a, J a = b.det (fun i => dlog ℚ (charts a i)) := by
    intro a
    cases a
    · exact hdetx.symm
    · exact hdety.symm
  have hne : ∀ a, J a ≠ 0 := by
    intro a
    cases a
    · exact one_ne_zero
    · exact hc
  have hg := (hJac hdeg H hH ev hht b charts hcharts J hdet hne).add hd
  rw [sub_add_cancel] at hg
  have hpx := minor_mean_penalty hH.nonneg (fun i => ev (x i)) hxhit
  have hpy := minor_mean_penalty hH.nonneg (fun i => ev (y i)) hyhit
  exact (hg.add (hpx.add hpy)).of_le
    (height_le_gain_add_penalties (ev ∘ J) (fun a i => ev (charts a i)) (map_one ev))

end Q472Jac
