import DengGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import DengSNCAtlas
import DengChangeRadius

/-! # Logarithmic frame bounds for Deng (2.4), (6.3) and (6.5)

On a punctured chart the radii need not all tend to zero: some chart
coordinates can be units. We absorb logarithms on the entire bounded interval
`0 < r ≤ R`. A separate margin `β - α i` at each coordinate yields a single
power of the product, not a sum of the pole orders. No index type needs to
be nonempty. The metric estimates on the frame itself are external inputs.
-/
noncomputable section
open Filter Topology
namespace Positive.Active.Deng

section Scalar

/-- Use `log (x⁻¹) ≤ (x⁻¹)^δ / δ` on the small side, and absorb the bounded
part (including radii above one) using `1 ≤ S^δ * x^(-δ)`. -/
private theorem log_factor_bound (R : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → x ≤ R →
      1 + |Real.log x| ≤ C * x ^ (-δ) := by
  let S := max 1 R
  have hS : 0 < S := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(1 + |Real.log S|) * S ^ δ + δ⁻¹, by positivity, ?_⟩
  intro x hx hxR
  have hxs : x ≤ S := hxR.trans (le_max_right _ _)
  have h1 : 1 ≤ S ^ δ * x ^ (-δ) := by
    calc
      1 = x ^ δ * x ^ (-δ) := by rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxs hδ.le)
        (Real.rpow_nonneg hx.le _)
  have hb := le_mul_of_one_le_right (show 0 ≤ 1 + |Real.log S| by positivity) h1
  rw [add_mul, mul_assoc]
  rcases le_total (Real.log x) 0 with h | h
  · rw [abs_of_nonpos h]
    refine add_le_add ((le_add_of_nonneg_right (abs_nonneg _)).trans hb) ?_
    rw [← Real.log_inv, Real.rpow_neg_eq_inv_rpow, ← div_eq_inv_mul]
    exact Real.log_le_rpow_div (inv_nonneg.mpr hx.le) hδ
  · rw [abs_of_nonneg h]
    have hu := (Real.log_le_log hx hxs).trans (le_abs_self _)
    exact ((add_le_add le_rfl hu).trans hb).trans (le_add_of_nonneg_right (by positivity))

variable {X : Type*} {l : Filter X} {r : X → ℝ} {R : ℝ}

/-- Real exponents, including negative ones. The shift keeps the base at
least one even at a unit coordinate of absolute value one. -/
theorem Slow.log_rpow (m : ℝ) (hr : ∀ᶠ x in l, 0 < r x ∧ r x ≤ R) :
    Slow l r (fun x => (1 + |Real.log (r x)|) ^ m) := by
  intro ε hε
  let t := max 1 m
  have ht : 0 < t := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨K, hK, hk⟩ := log_factor_bound R (div_pos hε ht)
  refine ⟨K ^ t, Real.rpow_pos_of_pos hK _, ?_⟩
  filter_upwards [hr] with x hx
  have h1 : 1 ≤ 1 + |Real.log (r x)| := le_add_of_nonneg_right (abs_nonneg _)
  refine (Real.rpow_le_rpow_of_exponent_le h1 (le_max_right 1 m)).trans ?_
  refine (Real.rpow_le_rpow (zero_le_one.trans h1) (hk _ hx.1 hx.2) ht.le).trans_eq ?_
  rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx.1.le _), ← Real.rpow_mul hx.1.le,
    neg_mul, div_mul_cancel₀ _ ht.ne']

/-- For an unshifted log and a negative exponent a neighbourhood of `r = 1`
must be excluded. Any positive lower bound on `|log r|` suffices. -/
theorem Slow.abs_log_rpow (m : ℝ) (hr : ∀ᶠ x in l, 0 < r x ∧ r x ≤ R)
    (hm : 0 ≤ m ∨ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, c ≤ |Real.log (r x)|) :
    Slow l r (fun x => |Real.log (r x)| ^ m) := by
  by_cases h : 0 ≤ m
  · exact (Slow.log_rpow m hr).mono (Eventually.of_forall fun _ =>
      Real.rpow_le_rpow (abs_nonneg _) (le_add_of_nonneg_left zero_le_one) h)
  obtain ⟨c, hc, hl⟩ := hm.resolve_left h
  intro ε hε
  obtain ⟨C, hC, hb⟩ := Slow.log_rpow 0 hr ε hε
  refine ⟨c ^ m * C, mul_pos (Real.rpow_pos_of_pos hc _) hC, ?_⟩
  filter_upwards [hl, hb] with x hx hb'
  rw [Real.rpow_zero] at hb'
  rw [mul_assoc]
  exact (Real.rpow_le_rpow_of_nonpos hc hx (le_of_not_ge h)).trans
    (le_mul_of_one_le_right (Real.rpow_nonneg hc.le _) hb')

end Scalar

section Product
variable {X ι : Type*} [Fintype ι] {l : Filter X} {r g : ι → X → ℝ}
  {R α : ι → ℝ} {β : ℝ}

/-- A strict gap in *each* coordinate spends exactly `β - α i` of its slow
factor. This works for all real weights and all positive radii. -/
theorem weighted_prod_bound_of_slow (hr : ∀ i, ∀ᶠ x in l, 0 < r i x)
    (hg : ∀ i, Slow l (r i) (g i)) (h0 : ∀ i, ∀ᶠ x in l, 0 ≤ g i x)
    (hα : ∀ i, α i < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l,
      (∏ i, r i x ^ (-α i) * g i x) ≤ C * (∏ i, r i x) ^ (-β) := by
  choose K hK hk using fun i => hg i (β - α i) (sub_pos.mpr (hα i))
  refine ⟨∏ i, K i, Finset.prod_pos (fun i _ => hK i), ?_⟩
  filter_upwards [eventually_all.mpr hr, eventually_all.mpr h0,
    eventually_all.mpr hk] with x hx hn hb
  rw [← Real.finsetProd_rpow Finset.univ (fun i => r i x) (fun i _ => (hx i).le),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Real.rpow_nonneg (hx i).le _) (hn i)) ?_
  intro i _
  refine (mul_le_mul_of_nonneg_left (hb i) (Real.rpow_nonneg (hx i).le (-α i))).trans_eq ?_
  rw [mul_left_comm, ← Real.rpow_add (hx i), show -α i + -(β - α i) = -β by ring]

/-- Products of nonnegative slow factors, each with its own radius. -/
theorem Slow.prod_radius (hr : ∀ i, ∀ᶠ x in l, 0 < r i x)
    (hg : ∀ i, Slow l (r i) (g i)) (h0 : ∀ i, ∀ᶠ x in l, 0 ≤ g i x) :
    Slow l (fun x => ∏ i, r i x) (fun x => ∏ i, g i x) := by
  intro ε hε
  simpa only [neg_zero, Real.rpow_zero, one_mul] using
    weighted_prod_bound_of_slow (α := fun _ => 0) hr hg h0 (fun _ => hε)

theorem Slow.log_prod (m : ι → ℝ) (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) :
    Slow l (fun x => ∏ i, r i x) (fun x => ∏ i, (1 + |Real.log (r i x)|) ^ m i) :=
  Slow.prod_radius (fun i => (hr i).mono fun _ h => h.1) (fun i => Slow.log_rpow (m i) (hr i))
    (fun i => Eventually.of_forall fun _ => Real.rpow_nonneg (by positivity) _)

theorem Slow.abs_log_prod (m : ι → ℝ) (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i)
    (hm : ∀ i, 0 ≤ m i ∨ ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, c ≤ |Real.log (r i x)|) :
    Slow l (fun x => ∏ i, r i x) (fun x => ∏ i, |Real.log (r i x)| ^ m i) :=
  Slow.prod_radius (fun i => (hr i).mono fun _ h => h.1)
    (fun i => Slow.abs_log_rpow (m i) (hr i) (hm i))
    (fun _ => Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)

/-- The customary unshifted `-log |zᵢ|` on a smaller polydisc. Its real powers
may be negative, with no extra lower-bound hypothesis on the logarithms. -/
theorem Slow.neg_log_prod (m : ι → ℝ) (hR : ∀ i, 0 < R i ∧ R i < 1)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) :
    Slow l (fun x => ∏ i, r i x) (fun x => ∏ i, (-Real.log (r i x)) ^ m i) := by
  have he (i : ι) : ∀ᶠ x in l, |Real.log (r i x)| = -Real.log (r i x) := by
    filter_upwards [hr i] with x hx
    exact abs_of_nonpos (Real.log_nonpos hx.1.le (hx.2.trans (hR i).2.le))
  have ht (i : ι) : ∀ᶠ x in l, -Real.log (R i) ≤ |Real.log (r i x)| := by
    filter_upwards [hr i, he i] with x hx h
    rw [h]
    exact neg_le_neg (Real.log_le_log hx.1 hx.2)
  refine (Slow.abs_log_prod m hr (fun i => Or.inr
    ⟨_, neg_pos.mpr (Real.log_neg (hR i).1 (hR i).2), ht i⟩)).mono ?_
  filter_upwards [eventually_all.mpr he] with x hx
  simp only [hx, le_refl]

/-- The convention `-log |zᵢ|²` in Deng (2.2) and the estimate before
(3.6) contributes only the constant `∏ i, 2 ^ m i`, even for real powers. -/
theorem Slow.neg_log_sq_prod (m : ι → ℝ) (hR : ∀ i, 0 < R i ∧ R i < 1)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) :
    Slow l (fun x => ∏ i, r i x) (fun x => ∏ i, (-Real.log ((r i x) ^ 2)) ^ m i) := by
  have hn : ∀ᶠ x in l, ∀ i, 0 ≤ -Real.log (r i x) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [hr i] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le (hx.2.trans (hR i).2.le))
  have hC : 0 < ∏ i, (2 : ℝ) ^ m i :=
    Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos (by norm_num) _
  refine ((Slow.neg_log_prod m hR hr).bounded_mul (b := fun _ => ∏ i, (2 : ℝ) ^ m i)
    hC (Eventually.of_forall fun _ => le_rfl) (hn.mono fun _ hx =>
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i) _)).mono ?_
  filter_upwards [hn] with x hx
  rw [← Finset.prod_mul_distrib]
  apply le_of_eq
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.log_pow, Nat.cast_ofNat, ← mul_neg, Real.mul_rpow (by norm_num) (hx i)]

/-- A finite family below one has a common strict upper bound below one.
Working in the left neighbourhood of one includes the empty family. -/
private theorem common_exponent {I : Type*} [Finite I] {a : I → ℝ} (h : ∀ i, a i < 1) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ i, a i < b := by
  have h0 : ∀ᶠ b in 𝓝[<] (1 : ℝ), 0 < b :=
    (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  have h1 : ∀ᶠ b in 𝓝[<] (1 : ℝ), b < 1 := self_mem_nhdsWithin
  have ha : ∀ᶠ b in 𝓝[<] (1 : ℝ), ∀ i, a i < b :=
    eventually_all.mpr fun i => (eventually_gt_nhds (h i)).filter_mono nhdsWithin_le_nhds
  exact (h0.and (h1.and ha)).exists

/-- Fixed-exponent logarithmic estimate: the only condition on each weight
is strict inequality with the *chosen* exponent, even if a weight is negative. -/
theorem weighted_log_prod_bound (m : ι → ℝ)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) (hα : ∀ i, α i < β) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in l,
      (∏ i, r i x ^ (-α i) * (1 + |Real.log (r i x)|) ^ m i) ≤
        C * (∏ i, r i x) ^ (-β) :=
  weighted_prod_bound_of_slow (fun i => (hr i).mono fun _ h => h.1)
    (fun i => Slow.log_rpow (m i) (hr i))
    (fun _ => Eventually.of_forall fun _ => Real.rpow_nonneg (by positivity) _) hα

/-- Weight any slow factor, including the unshifted log products above.
First bound the pure powers by `P^(-b)` up to a constant, then spend half
of the remaining gap on `f`. No factorization or sign of `f` is required. -/
theorem Slow.weighted_subpolar {f : X → ℝ} (hf : Slow l (fun x => ∏ i, r i x) f)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) (hα : ∀ i, α i < 1) :
    ∃ β B : ℝ, β < 1 ∧ 0 < B ∧ ∀ᶠ x in l,
      (∏ i, r i x ^ (-α i)) * f x ≤ B * (∏ i, r i x) ^ (-β) := by
  obtain ⟨b, -, hb, ha⟩ := common_exponent hα
  obtain ⟨K, hK, hk⟩ := weighted_log_prod_bound (fun _ => 0) hr ha
  simp only [Real.rpow_zero, mul_one] at hk
  let δ := (1 - b) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hb)
  obtain ⟨C, hC, hc⟩ := hf δ hδ
  refine ⟨b + δ, K * C, by unfold δ; linarith, mul_pos hK hC, ?_⟩
  filter_upwards [eventually_all.mpr hr, hk, hc] with x hx h hx'
  have hp : 0 < ∏ i, r i x := Finset.prod_pos fun i _ => (hx i).1
  have hw : 0 ≤ ∏ i, r i x ^ (-α i) :=
    Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hx i).1.le _
  refine (mul_le_mul_of_nonneg_left hx' hw).trans ?_
  refine (mul_le_mul_of_nonneg_right h (mul_nonneg hC.le (Real.rpow_nonneg hp.le _))).trans_eq ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hp, neg_add]

/-- Subpolarity for a single weighted product, in the order of the
existentials used for one dual norm. -/
theorem log_prod_subpolar (m : ι → ℝ)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) (hα : ∀ i, α i < 1) :
    ∃ β B : ℝ, β < 1 ∧ 0 < B ∧ ∀ᶠ x in l,
      (∏ i, r i x ^ (-α i) * (1 + |Real.log (r i x)|) ^ m i) ≤
        B * (∏ i, r i x) ^ (-β) := by
  obtain ⟨b, -, hb, ha⟩ := common_exponent hα
  obtain ⟨C, hC, hc⟩ := weighted_log_prod_bound m hr ha
  exact ⟨b, C, hb, hC, hc⟩

/-- The exponent is uniform in both coordinates and frame indices; constants
and neighbourhoods of the original estimates may depend on the frame index. -/
theorem uniform_subpolar_of_log_bound {J : Type*} [Finite J] {f : J → X → ℝ}
    {a : J → ι → ℝ} (m : J → ι → ℝ)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) (ha : ∀ j i, a j i < 1)
    (hf : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ x in l,
      f j x ≤ A * ∏ i, r i x ^ (-a j i) * (1 + |Real.log (r i x)|) ^ m j i) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧ (∀ j i, a j i < β) ∧
      ∀ j, ∃ B : ℝ, 0 < B ∧ ∀ᶠ x in l, f j x ≤ B * (∏ i, r i x) ^ (-β) := by
  obtain ⟨b, hb0, hb1, h⟩ := common_exponent (a := fun ji : J × ι => a ji.1 ji.2)
    (fun ji => ha ji.1 ji.2)
  refine ⟨b, hb0, hb1, fun j i => h (j, i), fun j => ?_⟩
  obtain ⟨A, hA, h'⟩ := hf j
  obtain ⟨C, hC, hc⟩ := weighted_log_prod_bound (α := a j) (m j) hr (fun i => h (j, i))
  refine ⟨A * C, mul_pos hA hC, ?_⟩
  filter_upwards [h', hc] with x hx hx'
  rw [mul_assoc]
  exact hx.trans (mul_le_mul_of_nonneg_left hx' hA.le)

/-- A one-sided logarithmic upper bound suffices for the primal frame. -/
theorem Slow.of_log_prod_bound {f : X → ℝ} (m : ι → ℝ)
    (hr : ∀ i, ∀ᶠ x in l, 0 < r i x ∧ r i x ≤ R i) {A : ℝ} (hA : 0 < A)
    (hf : ∀ᶠ x in l, f x ≤ A * ∏ i, (1 + |Real.log (r i x)|) ^ m i) :
    Slow l (fun x => ∏ i, r i x) f := by
  refine ((Slow.log_prod m hr).bounded_mul (b := fun _ => A) hA
    (Eventually.of_forall fun _ => le_rfl) ?_).mono hf
  exact Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ =>
    Real.rpow_nonneg (by positivity) _

end Product

section Chart
open AlgebraicGeometry
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
variable {Y : SchFT ℂ} {D : Set Y.X} {y : Y.ratPt} {U : Set Y.ratPt}
  {ι : Type*} [Fintype ι] {φ : Y.ratPt → ι → ℂ}

/-- In particular `he` is the product identity from `snc_log_equation`. -/
theorem Equation.radius_eq_prod_norm (a : Equation D y) (he : ∀ z, a.evalFn z = ∏ i, φ z i)
    (z : Y.ratPt) : a.radius z = ∏ i, ‖φ z i‖ := by
  change ‖a.evalFn z‖ = _
  rw [he, norm_prod]

/-- No additional bounds on chart coordinates are needed. Nonvanishing
comes from the boundary equation, boundedness from continuity at the centre. -/
theorem Equation.coord_bounds (a : Equation D y) (hD : IsClosed D)
    (hφ : ContinuousAt φ y) (he : ∀ z, a.evalFn z = ∏ i, φ z i) :
    ∀ i, ∀ᶠ p in punctOn D y U,
      0 < ‖φ p.val.val i‖ ∧ ‖φ p.val.val i‖ ≤ ‖φ y i‖ + 1 := by
  intro i
  have ht := (punct_nhds D y).comp (punctOn_val D y U)
  have hn := ((punct_val D y).comp (punctOn_val D y U)).eventually (a.pos hD)
  have hi : ContinuousAt (fun z => ‖φ z i‖) y :=
    ((continuous_apply i).continuousAt.comp hφ).norm
  filter_upwards [hn, ht.eventually (hi.tendsto.eventually_lt_const (lt_add_one _))] with p hp hu
  change 0 < a.radius p.val.val at hp
  rw [a.radius_eq_prod_norm he] at hp
  have hne := Finset.prod_ne_zero_iff.mp hp.ne' i (Finset.mem_univ i)
  exact ⟨lt_of_le_of_ne (norm_nonneg _) hne.symm, hu.le⟩

/-- A logarithmic estimate in one chart gives the `Slow` field at this
centre for *every* equation `b`, as required for zero weight. -/
theorem Equation.slow_of_log_bound (a b : Equation D y) (hD : IsClosed D)
    (hφ : ContinuousAt φ y) (he : ∀ z, a.evalFn z = ∏ i, φ z i)
    (m : ι → ℝ) {f : OffOn D U → ℝ} {A : ℝ} (hA : 0 < A)
    (hf : ∀ᶠ p in punctOn D y U, f p ≤ A * ∏ i, (1 + |Real.log ‖φ p.val.val i‖|) ^ m i) :
    Slow (punctOn D y U) (fun p => b.radius p.val.val) f := by
  apply (Slow.offOn_equation_iff hD a b f).mp
  simp_rw [a.radius_eq_prod_norm he]
  exact Slow.of_log_prod_bound m (a.coord_bounds hD hφ he) hA hf

/-- The `hb` argument of both `weightMap_surjective` and
`weightExtra_surjective`. Use the same exponent across the entire dual
frame and change from the chart equation `a` to any chosen generator `b`. -/
theorem Equation.dual_subpolar_of_log_bound (a b : Equation D y) (hD : IsClosed D)
    (hφ : ContinuousAt φ y) (he : ∀ z, a.evalFn z = ∏ i, φ z i)
    {J : Type*} [Finite J] {V : OffOn D U → Type*}
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    (d : J → (p : OffOn D U) → V p →L[ℂ] ℂ)
    {α : J → ι → ℝ} (m : J → ι → ℝ) (hα : ∀ j i, α j i < 1)
    (hd : ∀ j, ∃ A : ℝ, 0 < A ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ A * ∏ i, ‖φ p.val.val i‖ ^ (-α j i) * (1 + |Real.log ‖φ p.val.val i‖|) ^ m j i) :
    ∀ j, ∃ β B : ℝ, β < 1 ∧ 0 < B ∧ ∀ᶠ p in punctOn D y U,
      ‖d j p‖ ≤ B * b.radius p.val.val ^ (-β) := by
  obtain ⟨β, -, hβ, -, hb⟩ := uniform_subpolar_of_log_bound (f := fun j p => ‖d j p‖)
    m (a.coord_bounds hD hφ he) hα hd
  intro j
  obtain ⟨C, hC, hc⟩ := hb j
  have hc' : ∀ᶠ p in punctOn D y U, ‖d j p‖ ≤ C * a.radius p.val.val ^ (-β) := by
    simp_rw [a.radius_eq_prod_norm he]
    exact hc
  obtain ⟨B, hB, h⟩ := offOn_subpolar_change hD a b (f := fun p => ‖d j p‖) hC hc'
  exact ⟨β, B, hβ, hB, h⟩

end Chart
end Positive.Active.Deng
end
