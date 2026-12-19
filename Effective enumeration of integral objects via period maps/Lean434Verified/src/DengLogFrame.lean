import DengLogBounds
import DengWeightRestrict

/-! # From log-chart frame estimates to zero weight (Deng (2.4), (6.3))

An equation at one point need not generate the boundary ideal everywhere on
an arbitrary trivialising open. We keep its *same raw section* on an open
neighbourhood where it still generates. No coordinate is translated: a
coordinate that becomes a unit is just another bounded positive radius off D.
One punctured estimate for each of finitely many columns suffices on a common
smaller open, including at centres other than the original one.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4800

variable {ι : Type*}

/-- The shifted logarithm permits arbitrary real log powers even at unit radii.
Set both exponents to zero for coordinates omitted in an admissible chart. -/
def logFrameSize [Fintype ι] (α k : ι → ℝ) (z : ι → ℂ) : ℝ :=
  ∏ i, ‖z i‖ ^ α i * (1 + |Real.log ‖z i‖|) ^ k i

variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y z : Y.ratPt}
  {φ : Y.ratPt → ι → ℂ}

/-- The locus of validity of the *same* coordinates and regular generator.
This condition involves neither a metric nor any section of the frame. -/
def Equation.logLocus (a : Equation D y) (φ : Y.ratPt → ι → ℂ) : Set Y.ratPt :=
  {z | HolAt φ z ∧ ∃ b : Equation D z, b.a = a.a}

/-- Finite generation spreads the stalk identity; regularity of the raw
representative and holomorphy of the chart also persist on neighbourhoods. -/
theorem Equation.isOpen_logLocus (a : Equation D y) (φ : Y.ratPt → ι → ℂ) :
    IsOpen (a.logLocus φ) := by
  have := LocallyOfFiniteType.isLocallyNoetherian Y.π
  rw [isOpen_iff_mem_nhds]
  rintro z ⟨hφ, b, hb⟩
  have ht : Tendsto (fun p : Y.ratPt ↦ p.val.support) (𝓝 z) (𝓝 z.val.support) :=
    (Scheme.pt.continuous_support.comp continuous_subtype_val).tendsto z
  have hg := ((boundaryIdeal D).fg.fgAt z.val.support).eventually_eq
    (fgAt_span_singleton b.regular) b.gen
  filter_upwards [hφ.eventually, ht.eventually b.regular.eventually, ht.eventually hg]
    with p hp hr he
  exact ⟨hp, ⟨b.a, hr, he⟩, hb⟩

theorem Equation.logLocus_mem (a : Equation D y) (hφ : HolAt φ y) :
    a.logLocus φ ∈ 𝓝 y :=
  (a.isOpen_logLocus φ).mem_nhds ⟨hφ, a, rfl⟩

/-- Take a single genuine analytic chart, with inverse, inside the locus of
one generator. Its source can be chosen before any metric or frame is given. -/
theorem snc_log_frame_chart (hD : SNC Y.π D) (y : Y.ratPt) :
    ∃ (a : Equation D y) (n : ℕ) (e : Analytic.Chart Y.ratPt (Cn n)),
      y ∈ e.source ∧ (∀ p, a.evalFn p = ∏ i, e p i) ∧ e.source ⊆ a.logLocus e := by
  obtain ⟨a, n, φ, hφ, he⟩ := snc_log_equation hD y
  obtain ⟨e, hy, rfl, hs⟩ := hφ.exists_chart_subset (a.logLocus_mem hφ.holAt)
  exact ⟨a, n, e, hy, he, hs⟩

variable [Fintype ι]

/-- At a shifted centre we spend `ε + α i > 0` on coordinate `i`. The
comparison with an arbitrary reduced equation is made at this new centre. -/
theorem Equation.slow_of_log_frame_bound (a : Equation D y) (hD : IsClosed D)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i) (hz : z ∈ a.logLocus φ) (b : Equation D z)
    {α : ι → ℝ} (k : ι → ℝ) (hα : ∀ i, 0 ≤ α i) {f : OffOn D U → ℝ}
    {A : ℝ} (hA : 0 < A)
    (hf : ∀ᶠ p in punctOn D z U, f p ≤ A * logFrameSize α k (φ p.val.val)) :
    Slow (punctOn D z U) (fun p ↦ b.radius p.val.val) f := by
  obtain ⟨hφ, c, hc⟩ := hz
  have he' (p : Y.ratPt) : c.evalFn p = ∏ i, φ p i := by
    rw [Equation.evalFn, hc]
    exact he p
  apply (Slow.offOn_equation_iff hD c b f).mp
  simp_rw [c.radius_eq_prod_norm he']
  intro ε hε
  have gap (i : ι) : -α i < ε := (neg_nonpos.mpr (hα i)).trans_lt hε
  obtain ⟨C, hC, h⟩ := weighted_log_prod_bound (α := fun i ↦ -α i) k
    (c.coord_bounds (U := U) hD hφ.continuousAt he') gap
  simp only [neg_neg] at h
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [hf, h] with p hp hp'
  rw [mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left hp' hA.le)

section Frame
variable {κ : Type*} {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)]
  [∀ p, NormedSpace ℂ (V p)] {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s : OffOn D U → κ → ℂ}

/-- A pointwise estimate on a chart open gives the full `ZeroWeight` field
for each column, not just membership in the growth class at the initial point. -/
theorem ZeroWeight.of_log_bound (hD : IsClosed D) (a : Equation D y)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i) (hU : U ⊆ a.logLocus φ)
    (hs : ∀ j p, HolAt (fun q ↦ s q j) p) {α : ι → ℝ} (k : ι → ℝ)
    (hα : ∀ i, 0 ≤ α i) {A : ℝ} (hA : 0 < A)
    (hb : ∀ p, ‖m p (s p)‖ ≤ A * logFrameSize α k (φ p.val.val)) :
    ZeroWeight m s := by
  refine ⟨hs, fun z hz b ↦ ?_⟩
  exact a.slow_of_log_frame_bound hD he (hU hz) b k hα hA (Eventually.of_forall hb)

/-- Deng's unshifted `-log |zᵢ|²` convention. Only a *negative* log power
requires separation from `|zᵢ| = 1`. No constraint on an omitted coordinate
is necessary, even when its modulus passes through one. -/
theorem ZeroWeight.of_neg_log_sq_bound (hD : IsClosed D) (a : Equation D y)
    (he : ∀ p, a.evalFn p = ∏ i, φ p i) (hU : U ⊆ a.logLocus φ)
    (hs : ∀ j p, HolAt (fun q ↦ s q j) p) {α : ι → ℝ} (k : ι → ℝ)
    (hα : ∀ i, 0 ≤ α i) {A : ℝ} (hA : 0 < A)
    (hk : ∀ i, 0 ≤ k i ∨ ∃ c : ℝ, 0 < c ∧ ∀ p : OffOn D U, c ≤ |Real.log ‖φ p.val.val i‖|)
    (hb : ∀ p, ‖m p (s p)‖ ≤ A * ∏ i, ‖φ p.val.val i‖ ^ α i *
      (-Real.log (‖φ p.val.val i‖ ^ 2)) ^ k i) : ZeroWeight m s := by
  let r (p : OffOn D U) (i : ι) := ‖φ p.val.val i‖
  have bound (i : ι) : ∃ C : ℝ, 0 < C ∧ ∀ p, |(-Real.log (r p i ^ 2)) ^ k i| ≤
      C * (1 + |Real.log (r p i)|) ^ max (k i) 0 := by
    have aux (p : OffOn D U) : |(-Real.log (r p i ^ 2)) ^ k i| ≤
        (2 : ℝ) ^ k i * |Real.log (r p i)| ^ k i := by
      refine (Real.abs_rpow_le_abs_rpow _ _).trans_eq ?_
      rw [abs_neg, Real.log_pow, Nat.cast_ofNat, abs_mul, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
        Real.mul_rpow (by norm_num) (abs_nonneg _)]
    by_cases h : 0 ≤ k i
    · refine ⟨2 ^ k i, by positivity, fun p ↦ (aux p).trans ?_⟩
      rw [max_eq_left h]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
        (le_add_of_nonneg_left zero_le_one) h) (by positivity)
    obtain ⟨c, hc, hl⟩ := (hk i).resolve_left h
    refine ⟨2 ^ k i * c ^ k i, by positivity, fun p ↦ (aux p).trans ?_⟩
    rw [max_eq_right (le_of_not_ge h), Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc (hl p) (le_of_not_ge h))
      (by positivity)
  choose C hC h using bound
  have hprod : 0 < ∏ i, C i := Finset.prod_pos fun i _ ↦ hC i
  refine ZeroWeight.of_log_bound hD a he hU hs (fun i ↦ max (k i) 0) hα
    (mul_pos hA hprod) ?_
  intro p
  rw [mul_assoc, logFrameSize, ← Finset.prod_mul_distrib]
  refine (hb p).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hA.le)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), mul_left_comm (C i)]
  exact mul_le_mul_of_nonneg_left (h i p) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Even when the given bounds and holomorphy are only germs at `y`, one
open works for the whole finite frame. Neither the estimates nor the frame
are replaced by different representatives as the centre varies. -/
theorem exists_zeroWeight_log_frame (hD : IsClosed D) (hU : U ∈ 𝓝 y)
    (a : Equation D y) (hφ : HolAt φ y) (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    {J : Type*} [Finite J] {v : J → OffOn D U → κ → ℂ}
    (hv : ∀ j, ∀ᶠ p in punctOn D y U, ∀ l, HolAt (fun q ↦ v j q l) p)
    {α : J → ι → ℝ} (k : J → ι → ℝ) (hα : ∀ j i, 0 ≤ α j i)
    (hb : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖m p (v j p)‖ ≤ A * logFrameSize (α j) (k j) (φ p.val.val)) :
    ∃ (W : Set Y.ratPt) (i : W ⊆ U), IsOpen W ∧ y ∈ W ∧ W ⊆ a.logLocus φ ∧
      ∀ j, ZeroWeight (V := fun p ↦ V (OffOn.incl i p)) (restrictMetric i m)
        (v j ∘ OffOn.incl i) := by
  choose A hA hB using hb
  have ht := (eventually_all.mpr hv).and (eventually_all.mpr hB)
  rw [punctOn, punct, comap_comap, away, eventually_comap, eventually_nhdsWithin_iff] at ht
  obtain ⟨W, hw, ho, hy⟩ := mem_nhds_iff.mp (inter_mem hU (inter_mem (a.logLocus_mem hφ) ht))
  have i : W ⊆ U := fun _ h ↦ (hw h).1
  have hc : W ⊆ a.logLocus φ := fun _ h ↦ (hw h).2.1
  have hp (p : OffOn D W) := (hw p.property).2.2 p.val.property (OffOn.incl i p) rfl
  refine ⟨W, i, ho, hy, hc, fun j ↦ ?_⟩
  refine ZeroWeight.of_log_bound hD a he hc ?_ (k j) (hα j) (hA j) (fun p ↦ (hp p).2 j)
  intro l p
  exact ((hp p).1 j l).comp (regAt_subtype.mpr regAt_subtype_val)

end Frame

section Stalk
variable {J : Type*} [Fintype J] [DecidableEq J]
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (J → ℂ) →ₗ[ℂ] V p} {v : J → OffOn D U → J → ℂ}
  {d : J → (p : OffOn D U) → V p →L[ℂ] ℂ}

/-- Concrete two-sided frame data give a basis on the **original** stalk.
Only the surjectivity argument needs the dual norm bound. Shrinking the open
for zero weight does not alter either the coefficients or the germ map. -/
theorem weightMap_bijective_of_log_bounds (hD : SNC Y.π D) (hU : IsOpen U) (hy : y ∈ U)
    (a : Equation D y) (hφ : HolAt φ y) (he : ∀ p, a.evalFn p = ∏ i, φ p i)
    (hv : ∀ j, ∀ᶠ p in punctOn D y U, ∀ l, HolAt (fun q ↦ v j q l) p)
    {α γ : J → ι → ℝ} (k t : J → ι → ℝ) (hα : ∀ j i, 0 ≤ α j i) (hγ : ∀ j i, γ j i < 1)
    (hb : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖m p (v j p)‖ ≤ A * logFrameSize (α j) (k j) (φ p.val.val))
    (hd : ∀ᶠ p in punctOn D y U, ∀ i j, d i p (m p (v j p)) = if i = j then 1 else 0)
    (hd' : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ A * logFrameSize (-γ j) (t j) (φ p.val.val)) :
    ∃ w : ∀ j, WeightNear m y (v j), Function.Bijective (weightMap w) := by
  obtain ⟨W, i, ho, hyW, -, hw⟩ := exists_zeroWeight_log_frame hD.isClosed (hU.mem_nhds hy)
    a hφ he hv k hα hb
  have hW := ho.mem_nhds hyW
  have w (j : J) : WeightNear m y (v j) := (weightNear_restrict_iff hW i).mpr ((hw j).near hW)
  refine ⟨w, weightMap_injective hD hU hy w ?_, ?_⟩
  · filter_upwards [hd] with p hp
    apply Fintype.linearIndependent_iff.mpr
    intro c hc j
    have h := congrArg (m p) hc
    simp only [map_sum, map_smul, map_zero] at h
    rw [← dualFrame_eval (v := fun l ↦ m p (v l p)) (d := fun l ↦ d l p) hp c j, h, map_zero]
  · have ht := a.dual_subpolar_of_log_bound a hD.isClosed hφ.continuousAt he d t hγ hd'
    have hm : Tendsto (OffOn.incl i) (punctOn D y W) (punctOn D y U) :=
      (map_punctOn_incl D hW i).le
    have hs := weightMap_surjective (d := fun j p ↦ d j (OffOn.incl i p))
      hD ho hyW a hw (hm.eventually hd) (by
        intro j
        obtain ⟨β, B, hβ, hB, hh⟩ := ht j
        exact ⟨β, B, hβ, hB, hm.eventually hh⟩)
    intro g
    obtain ⟨u, hu⟩ := hs (weightRestrictEquiv m hW i g)
    refine ⟨u, (weightRestrictEquiv m hW i).injective ?_⟩
    rw [weightRestrictEquiv_weightMap]
    exact hu

end Stalk

#print axioms snc_log_frame_chart
#print axioms ZeroWeight.of_log_bound
#print axioms ZeroWeight.of_neg_log_sq_bound
#print axioms exists_zeroWeight_log_frame
#print axioms weightMap_bijective_of_log_bounds
end Positive.Active.Deng
end
