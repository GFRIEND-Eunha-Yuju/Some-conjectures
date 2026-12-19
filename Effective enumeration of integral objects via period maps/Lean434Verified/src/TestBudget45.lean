import TestChoose45
import TestRange45

/-! The contribution of all components in the exceptional locus is bounded
independently of the multiple of the line. Keep a separate multiplicity
budget per representative; division consumes only the matching budget. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng.SatSingular.FixedLoss45
open Surface44 DualCurve45 Fixed45
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π] [IsIntegral X]
  (dim : topologicalKrullDim X = 2) {S D L : X.Line}

private theorem consume {ι : Type*} (T : Finset ι) {u : ι} (hu : u ∈ T)
    (f : ι → ℝ) (m : ι → ℕ) (hm : 0 < m u) [DecidableEq ι] :
    f u + (∑ i ∈ T, ((if i = u then m i - 1 else m i : ℕ) : ℝ) * max 0 (f i)) ≤
      ∑ i ∈ T, (m i : ℝ) * max 0 (f i) := by
  calc
    _ ≤ (∑ i ∈ T, if i = u then max 0 (f i) else 0) +
        (∑ i ∈ T, ((if i = u then m i - 1 else m i : ℕ) : ℝ) * max 0 (f i)) := by
      exact add_le_add_left (by simpa only [Finset.sum_ite_eq',ite_eq_left hu] using le_max_right (0:ℝ) (f u)) _
    _ ≤ _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i = u
      · subst i
        rw [ite_eq_left rfl,ite_eq_left rfl,Nat.cast_sub hm,Nat.cast_one]
        exact le_of_eq (by ring)
      · rw [ite_eq_right h,ite_eq_right h,zero_add]

include π dim
/-- A nonzero section avoiding the specified stalk powers has a uniform
upper bound on its intersection with `S`. No smoothness of the components
and no independence of the numerical curve classes are required. -/
theorem section_bound {E : Set X} (T : Finset (Numerical.Test X))
    (rep : ∀ t : Numerical.Test X, Set.range t.i ⊆ E → ∃ u ∈ T, Set.range t.i = Set.range u.i)
    (nonpos : ∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → ev t (numClass S) ≤ 0)
    (s : Numerical.Test X → X.Raw) (hs : ∀ t, Cut t.i (cutLine π dim t) (s t))
    {a : X.Raw} (ha : L.Reg a) (hne : a ≠ 0) :
    ∀ m : Numerical.Test X → ℕ,
      (∀ u ∈ T, ¬ s u (curvePoint u) ^ m u ∣ a (curvePoint u)) →
      pair π dim (numClass L) (numClass S) ≤
        ∑ u ∈ T, (m u : ℝ) * max 0 (ev u (numClass S)) := by
  classical
  refine MovableDiv45.section_induction π dim (fun M b ↦ ∀ m : Numerical.Test X → ℕ,
      (∀ u ∈ T, ¬ s u (curvePoint u) ^ m u ∣ b (curvePoint u)) →
      pair π dim (numClass M) (numClass S) ≤
        ∑ u ∈ T, (m u : ℝ) * max 0 (ev u (numClass S))) ?_ ?_ ha hne
  · intro M b hb hu m _
    rw [UnitClass45.numClass_eq_zero_of_unit π hb hu, map_zero, LinearMap.zero_apply]
    exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  · intro M b t B c _ hc ih m avoid
    rw [numClass_mul π, map_add, LinearMap.add_apply, pair_cut π dim hc]
    have keep (v : Numerical.Test X) (hv : v ∈ T) : ¬ s v (curvePoint v) ^ m v ∣ b (curvePoint v) :=
      fun h ↦ avoid v hv (dvd_mul_of_dvd_right h _)
    by_cases ht : Set.range t.i ⊆ E
    · obtain ⟨u,hu,eq⟩ := rep t ht
      have pos : 0 < m u := Nat.pos_of_ne_zero (by
        intro h
        exact avoid u hu (by rw [h,pow_zero]; exact one_dvd _))
      let m' (v : Numerical.Test X) := if v = u then m v - 1 else m v
      have h' : ∀ v ∈ T, ¬ s v (curvePoint v) ^ m' v ∣ b (curvePoint v) := by
        intro v hv
        by_cases e : v = u
        · subst v
          simp only [m', ite_eq_left rfl]
          intro h
          apply avoid u hu
          have hd := Stalk45.cut_dvd_of_range_subset (hs u) hc eq.ge (curvePoint u)
          have p := mul_dvd_mul hd h
          rw [← pow_succ', Nat.sub_add_cancel pos] at p
          exact p
        · simpa only [m', ite_eq_right e] using keep v hv
      rw [Stalk45.ev_eq_of_range π dim eq]
      exact (add_le_add_right (ih m' h') _).trans
        (consume T hu (fun v ↦ ev v (numClass S)) m pos)
    · exact (add_le_of_nonpos_left (nonpos t ht)).trans (ih m keep)

/-- Strictly positive integral lines of positive square test the moving
condition; all exceptional contributions disappear after scaling. -/
theorem moving_pair_line (hm : NonpositiveOnMoving X S)
    (hD : ∀ t : Numerical.Test X, 0 < ev t (numClass D))
    (hsq : 0 < pair π dim (numClass D) (numClass D)) :
    pair π dim (numClass D) (numClass S) ≤ 0 := by
  obtain ⟨E, hE, hne, nonpos⟩ := hm
  obtain ⟨T,rep⟩ := exists_finite_tests π dim hE hne
  choose s hs using cutLine_spec π dim
  obtain ⟨m,hm⟩ := bounded_sections π dim hD hsq T s hs
  let b := ∑ u ∈ T, (m u : ℝ) * max 0 (ev u (numClass S))
  by_contra! hpos
  obtain ⟨n,⟨a,ha,hn,havoid⟩,hlarge⟩ := (hm.and (tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (b / pair π dim (numClass D) (numClass S))))).exists
  have h := section_bound π dim (S := S) T rep nonpos s hs ha hn m havoid
  rw [numClass_pow π, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact ((div_lt_iff₀ hpos).mp hlarge).not_ge h

#print axioms section_bound
#print axioms moving_pair_line
end Positive.Active.Deng.SatSingular.FixedLoss45
end
