import DengBaseBigDim
import OAI.NumberTheory.Vojta.Geometry.Numerical.MorseEstimate

/-! # Local positivity, top volume and subtraction of a fixed twist

The algebraic argument uses the restriction inequality on one smooth cut, not a
proportionality of numerical classes. The analytic estimate is local on a fixed
window, with an arbitrarily small negative error allowed outside it. We keep
analytic integration and the algebraic Hilbert leading coefficient distinct.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback

open Deng Deng.MetricCocycle OAI.NumberTheory.Transcendence.PeriodRelations.Picard
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
open Deng.SmoothMetric
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 850000
namespace Deng.SmoothMetric
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Geometry.Numerical

namespace Morse

section Differences
variable {d : ℕ} {f : ℤ → ℤ} {a : ℤ}

/-- The normalized leading coefficient picks up the dimension factor. -/
private theorem timesSteps (h : Leading d f a) :
    Leading (d+1) (fun n => (n+1) * f n) ((↑d + 1) * a) := by
  induction d generalizing f with
  | zero =>
    rw [Leading] at h
    rw [Leading.succ, Leading]
    filter_upwards [h, show ∀ᶠ n in atTop, f (n-1) = a from by
      obtain ⟨m,hm⟩ := eventually_atTop.mp h
      filter_upwards [eventually_ge_atTop (m+1)] with n hn using hm _ (by omega)] with n hh he
    rw [hh,he,Nat.cast_zero]; ring
  | succ d ih =>
    rw [Leading.succ, Nat.cast_succ, add_mul, one_mul]
    apply ((ih (Leading.succ.mp h)).add (h.shift (-1))).congr
    exact Eventually.of_forall fun n => by ring_nf

private theorem stretch (h : Leading d f a) {c : ℤ} (hc : 0 < c) :
    Leading d (fun n => f (c*n)) (c^d * a) := by
  induction d generalizing f a with
  | zero =>
    rw [Leading] at h ⊢
    obtain ⟨m,hm⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop m,eventually_ge_atTop (0 : ℤ)] with i hi hp
    rw [pow_zero,one_mul]
    exact hm _ (hi.trans (le_mul_of_one_le_left hp (by omega)))
  | succ d ih =>
    have e (k : ℤ) (hk : 0 ≤ k) : Leading d (fun n => f n - f (n-k)) (k*a) := by
      induction k, hk using Int.leInduction with
      | base => simpa using Leading.zero d
      | succ k hk ih' =>
        rw [add_mul,one_mul]
        refine (ih'.add ((Leading.succ.mp h).shift (-k))).congr (Eventually.of_forall fun n => ?_)
        rw [show n + -k = n-k by omega, show n-k-1 = n-(k+1) by omega]
        omega
    rw [Leading.succ,pow_succ,mul_assoc]
    refine (ih (e c hc.le)).congr (Eventually.of_forall fun n => ?_)
    rw [mul_sub,mul_one]
end Differences

variable {k : Type} [Field k] {X Y : Scheme.{0}} {d : ℕ}

/-- The cut may be disconnected. Multiplication by a globally generated
factor does not decrease `hd`, even in that case. -/
private theorem grow [Nonempty X] (π : X ⟶ Sp k) [IsProjective π] [Smooth π]
    (D B : X.Line) (hb : B.GloballyGenerated) : hd π D ≤ hd π (D * B) := by
  have := IsProjective.isProper π
  have := isNoetherian_of_finiteType π
  let P : Scheme.{0} → Prop := fun T => ∀ (ρ : T ⟶ Sp k) [IsProjective ρ] [Smooth ρ],
    ∀ D B : T.Line, B.GloballyGenerated → hd ρ D ≤ hd ρ (D * B)
  refine clopen_induction (X := X) P ?_ ?_ π D B hb
  · intro T _ ρ _ _ M F hf
    have := ρ.isIntegral_of_smooth
    exact hd_le_mul ρ hf.eff M
  · intro T U V _ _ _ j _ _ i _ _ hc hu hv ρ _ _ M F hf
    have := IsProjective.of_isClosedImmersion j
    have := IsProjective.of_isClosedImmersion i
    rw [hd_split ρ j i hc,hd_split ρ j i hc,map_mul,map_mul]
    exact add_le_add (hu _ _ _ (hf.pull j)) (hv _ _ _ (hf.pull i))

variable [IsAlgClosed k]

/-- A smooth very ample Hilbert function has a leading coefficient. We only
need existence, not an assumption identifying it with an integral. -/
theorem leading [Nonempty X] {π : X ⟶ Sp k} [IsProjective π] [Smooth π]
    (hp : Numerical.Pure π d) {A : X.Line} (ha : A.IsVeryAmple π) :
    ∃ μ, Leading d (fun n => hd π (A ^ n)) μ := by
  induction d generalizing X with
  | zero =>
    obtain ⟨_,_⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    exact ⟨hd π 1, Eventually.of_forall fun n => by simp only [hd_discrete]⟩
  | succ d ih =>
    have := IsProjective.isProper π
    have := isNoetherian_of_finiteType π
    let P : Scheme.{0} → Prop := fun T => ∀ (ρ : T ⟶ Sp k) [IsProjective ρ] [Smooth ρ],
      Numerical.Pure ρ (d+1) → ∀ B : T.Line, B.IsVeryAmple ρ →
        ∃ μ, Leading (d+1) (fun n => hd ρ (B ^ n)) μ
    refine clopen_induction (X := X) P ?_ ?_ π hp A ha
    · intro T _ ρ _ _ hρ B hb
      have := ρ.isIntegral_of_smooth
      obtain ⟨_,_,j,_,_,_,hy,_,hj⟩ := hyperplane hb hρ
      obtain ⟨μ,hμ⟩ := ih hy (hb.pull_immersion j)
      refine ⟨μ,Leading.succ.mpr (hμ.congr ?_)⟩
      filter_upwards [hj.eventually hb 1] with n hn
      rw [mul_one,map_zpow] at hn
      rw [zpow_sub,zpow_one,← div_eq_mul_inv,hn]
    · intro T U V _ _ _ j _ _ i _ _ hc hu hv ρ _ _ hρ B hb
      have := IsProjective.of_isClosedImmersion j
      have := IsProjective.of_isClosedImmersion i
      obtain ⟨u,hu⟩ := hu _ (hρ.pull j) _ (hb.pull_immersion j)
      obtain ⟨v,hv⟩ := hv _ (hρ.pull i) _ (hb.pull_immersion i)
      refine ⟨u+v,(hu.add hv).congr (Eventually.of_forall fun n => ?_)⟩
      rw [hd_split ρ j i hc,map_zpow,map_zpow]

variable {π : X ⟶ Sp k} [IsProjective π] {H A : X.Line} {j : Y ⟶ X}
  [Nonempty Y] [IsClosedImmersion j] [IsProjective (j ≫ π)] [Smooth (j ≫ π)] {s : X.Raw}

omit [IsAlgClosed k] in
/-- The total cost of imposing `r` copies of one cut, without assuming `H`
numerically proportional to the line being cut. -/
theorem loss (hj : Cut j H s) (hh : H.GloballyGenerated) (D : X.Line) (r : ℕ) :
    hd π D - hd π (D / H ^ r) ≤ (r : ℤ) * hd (j ≫ π) (j.lineMap D) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e := (hj.restriction π (D / H ^ r)).2.1
    have g := grow (j ≫ π) (j.lineMap (D / H ^ r)) _ ((hh.pow r).pull j)
    rw [← map_mul,div_mul_cancel] at g
    rw [pow_succ,← div_div,Nat.cast_succ,add_mul,one_mul]
    omega

variable [IsIntegral X]

omit [IsAlgClosed k] in
/-- Finite Hilbert test. One extra copy of `H` gives bigness, not just
rational effectivity. The line whose bigness is proved need not be ample. -/
theorem big_of_survival (hj : Cut j H s) (hh : H.IsVeryAmple π) {n : ℕ} (hn : 0 < n)
    (hs : ((n : ℤ)+1) * hd (j ≫ π) (j.lineMap A ^ n) < hd π (A ^ n)) : Big (A / H) := by
  have e := loss (π := π) hj hh.globallyGenerated (A ^ n) (n+1)
  rw [Nat.cast_succ,map_pow] at e
  have u : Eff (A ^ n / H ^ (n+1)) := (eff_iff_hd π).mpr (by omega)
  have h := (ample_of_very hh).big.mul_qEff u.qEff
  rw [pow_succ,← div_div,mul_div_cancel,← div_pow] at h
  exact h.of_pow hn

omit [IsAlgClosed k] in
/-- Algebraic Morse test with the dimension factor: the normalized top
Hilbert coefficient exceeds `dim X` times a bound for the cut coefficient.
The bound may come from a larger line on the cut. -/
theorem big_of_leading_bound (hj : Cut j H s) (hh : H.IsVeryAmple π)
    {μ ν : ℤ} (hμ : Leading (d+1) (fun n => hd π (A ^ n)) μ)
    {f : ℤ → ℤ} (hν : Leading d f ν)
    (hle : ∀ n : ℕ, hd (j ≫ π) (j.lineMap A ^ n) ≤ f n)
    (h : ((d : ℤ)+1)*ν < μ) : Big (A / H) := by
  have good := (hμ.sub (timesSteps hν)).eventually_pos (sub_pos.mpr h)
  obtain ⟨n,hn,he⟩ := ((eventually_gt_atTop (0 : ℤ)).and good).exists
  refine big_of_survival hj hh (n := n.toNat) (by omega) ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hle _) (by omega)) ?_
  rw [← zpow_natCast,Int.toNat_of_nonneg hn.le]
  exact sub_pos.mp he

omit [IsAlgClosed k] in
/-- No comparison of `A` and `H` in numerical class space. -/
theorem big_of_morse (hj : Cut j H s) (hh : H.IsVeryAmple π)
    {μ ν : ℤ} (hμ : Leading (d+1) (fun n => hd π (A ^ n)) μ)
    (hν : Leading d (fun n => hd (j ≫ π) (j.lineMap A ^ n)) ν)
    (h : ((d : ℤ)+1)*ν < μ) : Big (A / H) :=
  big_of_leading_bound hj hh hμ hν (fun n => by rw [zpow_natCast]) h

/-- The loss for the whole pencil `H * L^m` is `O(m^d)` on the cut of a
`(d+1)`-fold. In particular super-`m^d` growth of the leading coefficients
already suffices. No positivity assumption on `L` is used. -/
theorem big_of_superlinear_ratio [Smooth π] (hp : Numerical.Pure π (d+1))
    (hh : H.IsVeryAmple π) {L : X.Line}
    (hg : ∀ K : ℤ, ∃ m : ℕ, 0 < m ∧ ∃ μ : ℤ,
      Leading (d+1) (fun n => hd π ((H * L ^ m) ^ n)) μ ∧ K * (m : ℤ)^d < μ) : Big L := by
  have := IsProjective.isProper π
  obtain ⟨_,_,i,_,_,_,hy,_,hi⟩ := hyperplane hh hp
  obtain ⟨r,hr,hc⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((ample_of_very hh).eventually_isVeryAmple_mul (H * L)⁻¹ π)).exists
  let C := H ^ r
  have hC : C.IsVeryAmple π := hh.pow hr
  obtain ⟨ν,hν⟩ := leading hy (hC.pull_immersion i)
  obtain ⟨m,hm,μ,hμ,gt⟩ := hg (((d : ℤ)+1)*ν)
  have hb : (C ^ m / (H * L ^ m)).GloballyGenerated := by
    have e := (hc.globallyGenerated.pow m).mul (hh.globallyGenerated.pow (m-1))
    change ((C * (H * L)⁻¹) ^ m * H ^ (m-1)).GloballyGenerated at e
    rw [show (C * (H * L)⁻¹) ^ m * H ^ (m-1) = C ^ m / (H * L ^ m) by
      have eH : H ^ m = H * H ^ (m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
      rw [mul_pow,inv_pow,mul_pow,eH,mul_right_comm H,← div_eq_mul_inv,← div_div,
        div_mul_cancel]] at e
    exact e
  have hs := stretch hν (show 0 < (m : ℤ) by exact_mod_cast hm)
  have he : Big ((H * L ^ m) / H) := by
    refine big_of_leading_bound hi hh hμ hs ?_ (by nlinarith only [gt])
    intro n
    have h := grow (i ≫ π) (i.lineMap (H * L ^ m) ^ n) _ ((hb.pull i).pow n)
    rw [← mul_pow,← map_mul,mul_div_cancel,map_pow,← pow_mul] at h
    rw [← Nat.cast_mul,zpow_natCast]
    exact h
  rw [mul_div_cancel_left] at he
  exact he.of_pow hm

/-- Full-degree growth of the very ample perturbations is sufficient.
The perturbation need not have a fixed multiple of `L` as a factor of `H`. -/
theorem big_of_twisted_degrees [Smooth π] (hp : Numerical.Pure π (d+1))
    (hh : H.IsVeryAmple π) {L : X.Line} {c : ℝ} (hc : 0 < c)
    (hg : ∃ᶠ m : ℕ in atTop, ∃ μ : ℤ,
      Leading (d+1) (fun n => hd π ((H * L ^ m) ^ n)) μ ∧ c * (m : ℝ)^(d+1) ≤ μ) : Big L := by
  refine big_of_superlinear_ratio hp hh fun K => ?_
  obtain ⟨m,⟨μ,hμ,le⟩,hm,hK⟩ := (hg.and_eventually ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop ((K : ℝ)/c))))).exists
  refine ⟨m,hm,μ,hμ,?_⟩
  have step : (K : ℝ) * m^d < (μ : ℝ) := by
    apply lt_of_lt_of_le _ le
    rw [pow_succ',← mul_assoc,mul_comm c]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ hc).mp hK) (by positivity)
  exact_mod_cast step
end Morse

section Window
open TopologicalSpace Analytic.Form
open scoped ComplexOrder
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
  {d : ℕ} {α β : Form Y} {n m : ℕ}

private theorem power_deriv (u v : Analytic.Ext (Cn n)) (hv : Commute v u)
    (B : Basis (Fin m) ℝ (Cn n)) (t : ℝ) :
    HasDerivAt (fun r : ℝ => (Analytic.Ext.eval B ((u + (r:ℂ) • v)^(d+1))).re)
      (Analytic.Ext.eval B (((d:ℂ)+1) • ((u + (t:ℂ) • v)^d * v))).re t := by
  let F (z : ℂ) := u + z • v
  have ht : HasDerivAt F v (t : ℂ) := by
    simpa only [one_smul] using (((hasDerivAt_id' (t:ℂ)).smul_const v).const_add u)
  have ht' : HasDerivAt (fun z => F z ^ (d+1))
      (((d:ℂ)+1) • (F (t:ℂ)^d * v)) (t:ℂ) := by
    have hc : Commute v (F (t:ℂ)) := hv.add_right ((Commute.refl v).smul_right _)
    have he := ht.pow' (d+1)
    have eq : ∀ i ∈ Finset.range (d+1),
        F (t:ℂ)^((d+1).pred-i) * v * F (t:ℂ)^i = F (t:ℂ)^d * v := by
      intro i hi
      rw [mul_assoc,(hc.pow_right i).eq,← mul_assoc,← pow_add,Nat.pred_succ,
        Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    rw [Finset.sum_congr rfl eq,Finset.sum_const,Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_succ] at he
    exact he
  let E := (Analytic.Ext.eval B).toContinuousLinearMap
  exact (E.hasFDerivAt.comp_hasDerivAt _ ht').real_of_complex

omit [CManifold Y] in
private theorem pos_eval (hd : PureDim Y d) (τ : KForm Y)
    {e : Analytic.Chart Y (Cn n)} {z : Cn n} (hz : z ∈ e.target)
    (B : Basis (Fin m) ℝ (Cn n)) (hB : Paired B) :
    0 < Analytic.Ext.eval B (τ.form.eval e.symm z ^ d) := by
  have h := (τ.positive e hz).eval_pow_pos B hB
  rwa [(cn_dim n).trans (pure_n hd e hz).symm] at h

/-- The derivative of the volume density has the sign of the trace of the
variation at the point of evaluation. The sign is not needed elsewhere. -/
private theorem derivative_nonneg (hd : PureDim Y (d+1)) (τ : KForm Y) (db : β.HasDeg 2)
    {e : Analytic.Chart Y (Cn n)} {z : Cn n} (hz : z ∈ e.target)
    (B : Basis (Fin m) ℝ (Cn n)) (hB : Paired B)
    (h : ∀ v, 0 ≤ (flat (β.eval e.symm z) v v).re) :
    0 ≤ (Analytic.Ext.eval B (((d:ℂ)+1) •
      (τ.form.eval e.symm z^d * β.eval e.symm z))).re := by
  have hl : (τ.Λ β).HasDeg 0 := τ.Λ_deg db
  have he := congrArg (fun a : Form Y => a.eval e.symm z) (trace_top hd τ db)
  rw [eval_mul,eval_pow _ _ (tests_chart e hz),← hl.ofFun_value,eval_ofFun (tests_chart e hz),
    ← Algebra.commutes,← Algebra.smul_def,eval_smul,eval_mul,eval_pow _ _ (tests_chart e hz)] at he
  have hn := trace_bound (ξ := β) hd τ hz (r := 0) (fun v => by rw [zero_mul]; exact h v)
  rw [zero_mul] at hn
  have hp := Complex.pos_iff.mp (pos_eval hd τ hz B hB)
  rw [← he,map_smul,smul_eq_mul,Complex.mul_re,← hp.2,mul_zero,sub_zero]
  exact mul_nonneg hn hp.1.le

/-- Monotonicity of the top wedge on a single tangent space. The two
Kähler forms need not be ordered on the rest of the manifold. -/
theorem eval_pow_mono (hd : PureDim Y (d+1)) (τ σ : KForm Y)
    {e : Analytic.Chart Y (Cn n)} {z : Cn n} (hz : z ∈ e.target)
    (B : Basis (Fin m) ℝ (Cn n)) (hB : Paired B)
    (h : ∀ v, (flat (τ.form.eval e.symm z) v v).re ≤ (flat (σ.form.eval e.symm z) v v).re) :
    Analytic.Ext.eval B (τ.form.eval e.symm z ^ (d+1)) ≤
      Analytic.Ext.eval B (σ.form.eval e.symm z ^ (d+1)) := by
  let ξ := σ.form - τ.form
  have c : Curvature ξ := (curvature_kform σ).sub (curvature_kform τ)
  have deg : ξ.HasDeg 2 := c.type.deg
  have hc : Commute (ξ.eval e.symm z) (τ.form.eval e.symm z) := by
    have eq := congrArg (fun a : Form Y => a.eval e.symm z) (deg.comm_even (by decide) τ.form)
    rw [eval_mul,eval_mul] at eq
    exact eq
  have f := power_deriv (d := d) _ _ hc B
  let F (t : ℝ) := (Analytic.Ext.eval B
    ((τ.form.eval e.symm z + (t:ℂ) • ξ.eval e.symm z)^(d+1))).re
  have hm : MonotoneOn F (Set.Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ..)
      (fun t _ => (f t).continuousAt.continuousWithinAt)
      (fun t _ => (f t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    have hs : Strict (τ.form + (t:ℂ) • ξ) := by
      have a := ((strict_kform τ).smul (sub_pos.mpr ht.2)).add ((strict_kform σ).smul ht.1)
      convert a using 1
      dsimp [ξ]; module
    let ω : KForm Y := ⟨_,((curvature_kform τ).add (c.smul t)).closed,fun g _ hh => hs g _ hh⟩
    have he := derivative_nonneg hd ω deg hz B hB (by
      intro v
      unfold ξ
      rw [eval_sub,flat_apply,map_sub,Complex.sub_re,sub_nonneg,← flat_apply,← flat_apply]
      exact h v)
    dsimp only [ω] at he
    rw [eval_add,eval_smul] at he
    rw [show deriv F t = _ from (f t).deriv]
    exact he
  refine Complex.le_def.mpr ⟨?_,(Complex.pos_iff.mp (pos_eval hd τ hz B hB)).2.symm.trans
    (Complex.pos_iff.mp (pos_eval hd σ hz B hB)).2⟩
  have he := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simpa only [F,ξ,Complex.ofReal_zero,zero_smul,add_zero,Complex.ofReal_one,one_smul,
    eval_sub,add_sub_cancel] using he

/-- One fixed open window works for *all* errors. In particular the point
of strictness must not be a moving contact point. -/
def WindowApprox (L : HolLine Y) (τ : KForm Y) : Prop :=
  ∃ (x : Y) (U : Set Y) (a : ℝ), U ∈ 𝓝 x ∧ 0 < a ∧
    ∀ ε : ℝ, 0 < ε → ∃ ξ, (frames L).HasMetric ξ ∧ Above ξ τ (-ε) ∧
      ∀ y ∈ U, StrictAt (ξ - (a : ℂ) • τ.form) y

variable {τ : KForm Y} {L : HolLine Y}

theorem WindowApprox.weak (hw : WindowApprox L τ) : Weak L τ := by
  obtain ⟨_,_,_,_,_,h⟩ := hw
  intro ε hε
  obtain ⟨ξ,hξ,hp,_⟩ := h ε hε
  exact ⟨ξ,hξ,hp⟩

/-- A single semipositive metric with one positive point is a special case,
not a smoothness requirement on the limiting metric in `WindowApprox`. -/
theorem windowApprox_of_strictAt (τ : KForm Y) (hm : (frames L).HasMetric α)
    (hp : Semipositive α) {x : Y} (hx : StrictAt α x) : WindowApprox L τ := by
  obtain ⟨n,e,he,h⟩ := hx
  have hc : Continuous (fun t : ℝ => α.eval e.symm (e x) -
      (t:ℂ) • τ.form.eval e.symm (e x)) :=
    continuous_const.sub (Complex.continuous_ofReal.smul continuous_const)
  have he' : ∀ᶠ t : ℝ in 𝓝 0, PosCone ((α - (t:ℂ) • τ.form).eval e.symm (e x)) := by
    have ht : Tendsto (fun t : ℝ => α.eval e.symm (e x) - (t:ℂ) • τ.form.eval e.symm (e x))
        (𝓝 0) (𝓝 (α.eval e.symm (e x))) := by simpa using hc.tendsto 0
    simpa only [eval_sub,eval_smul] using ht.eventually (cone_nhds h)
  obtain ⟨a,ha,pa⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    (he'.filter_mono nhdsWithin_le_nhds)).exists
  let U := {y | StrictAt (α - (a:ℂ) • τ.form) y}
  refine ⟨x,U,a,(isOpen_strictAt _).mem_nhds ⟨n,e,he,pa⟩,ha,fun ε hε => ?_⟩
  refine ⟨α,hm,?_,fun y hy => hy⟩
  change Strict (α - ((-ε:ℝ):ℂ) • τ.form)
  apply strict_of_cover (hm.choose_spec.curvature.sub ((curvature_kform τ).smul (-ε)))
  intro y
  obtain ⟨m,g,hg⟩ := CManifold.exists_dim y
  refine ⟨m,g,hg,fun v hv => ?_⟩
  rw [eval_sub,eval_smul,flat_apply,map_sub,map_smul,Complex.sub_re,smul_eq_mul,
    Complex.re_ofReal_mul,← flat_apply,← flat_apply,neg_mul,sub_neg_eq_add]
  exact add_pos_of_nonneg_of_pos (hp _ _ (g.map_source hg) v hv)
    (mul_pos hε (posCone_of (τ.positive g (g.map_source hg)) v hv))

variable [T2Space Y] [CompactSpace Y]

/-- The constant is fixed before the comparison metric and the size of
its lower bound are chosen. No upper curvature bound is used. -/
theorem window_mass (hd : PureDim Y (d+1)) (τ : KForm Y) {x : Y} {U : Set Y} (hU : U ∈ 𝓝 x) :
    ∃ c : ℝ, 0 < c ∧ ∀ (σ : KForm Y) (r : ℝ), 0 < r →
      (∀ y ∈ U, StrictAt (σ.form - (r:ℂ) • τ.form) y) →
      c * r^(d+1) < (manifoldIntegral (σ.form^(d+1))).re := by
  obtain ⟨f,hf,ht,_,hb,he⟩ := HasBump.exists_bump hU
  have hs : SmoothOn (fun y => (f y : ℂ)) (⊤ : Opens Y) := fun y _ => (hf y).ofReal
  let b : Form Y := ofFun (fun y => (f y : ℂ)) hs
  let V := τ.form^(d+1) * b
  have eq {n : ℕ} (e : Analytic.Chart Y (Cn n)) (z : Cn n) (hz : z ∈ e.target) :
      V.eval e.symm z = (f (e.symm z) : ℂ) • τ.form.eval e.symm z ^ (d+1) := by
    unfold V
    rw [eval_mul,eval_pow _ _ (tests_chart e hz),
      show b.eval e.symm z = algebraMap ℂ _ (f (e.symm z) : ℂ) from eval_ofFun (tests_chart e hz),
      Algebra.smul_def, Algebra.commutes]
  have pos : 0 < manifoldIntegral V := by
    refine manifoldIntegral_pos _ ?_ x ?_
    · intro n e m B hB z hz
      rw [eq e z hz,map_smul,smul_eq_mul]
      exact mul_nonneg (Complex.nonneg_iff.mpr ⟨(hb _).1,rfl⟩) (pos_eval hd τ hz B hB).le
    · intro n e m B hB hx
      rw [eq e _ (e.map_source hx),e.left_inv hx,show f x = 1 from he.self_of_nhds,
        Complex.ofReal_one,one_smul]
      exact pos_eval hd τ (e.map_source hx) B hB
  refine ⟨(manifoldIntegral V).re/2,half_pos (Complex.pos_iff.mp pos).1,fun σ r hr hσ => ?_⟩
  let ρ : KForm Y := ⟨_,((curvature_kform τ).smul r).closed,
    fun e _ hz => (strict_kform τ).smul hr e _ hz⟩
  let D := σ.form^(d+1) - ((r^(d+1)/2:ℝ):ℂ) • V
  have dp {n : ℕ} (e : Analytic.Chart Y (Cn n)) {m : ℕ} (B : Basis (Fin m) ℝ (Cn n))
      (hB : Paired B) (z : Cn n) (hz : z ∈ e.target) : 0 < Analytic.Ext.eval B (D.eval e.symm z) := by
    unfold D
    rw [eval_sub,eval_pow _ _ (tests_chart e hz),eval_smul,eq e _ hz,
      map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_pos]
    by_cases hy : e.symm z ∈ U
    · have h := StrictAt.positive ((curvature_kform σ).sub ((curvature_kform τ).smul r)) e hz
        (hσ _ hy)
      have le := eval_pow_mono hd ρ σ hz B hB (by
        intro v
        by_cases hv : v = 0
        · simp [hv]
        have a := posCone_of h v hv
        rw [eval_sub,flat_apply,map_sub,Complex.sub_re,← flat_apply,← flat_apply] at a
        exact (sub_pos.mp a).le)
      refine lt_of_lt_of_le ?_ le
      dsimp only [ρ]
      rw [eval_smul,smul_pow,map_smul,smul_eq_mul,← mul_assoc,← Complex.ofReal_pow,
        ← Complex.ofReal_mul]
      apply mul_lt_mul_of_pos_right _ (pos_eval hd τ hz B hB)
      apply Complex.lt_def.mpr
      simp only [Complex.ofReal_re,Complex.ofReal_im,and_true]
      have hpos : 0 < r^(d+1) := pow_pos hr _
      exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (hb _).2) (half_lt_self hpos)
    · have h0 : f (e.symm z) = 0 := notMem_tsupport_iff_eventuallyEq.mp (mt (@ht _) hy)
        |>.self_of_nhds
      rw [h0,Complex.ofReal_zero,zero_mul,mul_zero]
      exact pos_eval hd σ hz B hB
  have p := manifoldIntegral_pos D (fun e _ B hB z hz => (dp e B hB z hz).le) x
    (fun e _ B hB hx => dp e B hB _ (e.map_source hx))
  unfold D at p
  rw [map_sub,map_smul,smul_eq_mul,sub_pos,Complex.lt_def,Complex.re_ofReal_mul] at p
  linarith only [p.1]
end Window

section Invariance
open Analytic.Form TopologicalSpace
variable {Y : Type} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    {α β : Form Y} {L : HolLine Y}

/-- The quotient metric has a single global weight in the unit frame. -/
theorem metric_sub_potential (h : (frames L).HasMetric α) (g : (frames L).HasMetric β) :
    ∃ u : Form Y, u.HasDeg 0 ∧ bar u = u ∧ ddbar u = α - β := by
  have q := metric_mul h (Deng.SmoothMetric.inverse g)
  rw [mul_inv_cancel, ← sub_eq_add_neg] at q
  obtain ⟨u,p,hu⟩ := q.choose_spec.local_on (U := ⊤) (f := 1) (fun x _ =>
    ⟨1,LineBundle.regAt_one (HolSheaf Y) x,map_one vals⟩)
  rw [restr_refl] at hu
  exact ⟨u,p.deg,p.real,hu⟩

theorem metric_sub_exact (h : (frames L).HasMetric α) (g : (frames L).HasMetric β) :
    ∃ γ : Form Y, Form.d γ = α - β := by
  obtain ⟨u,_,_,hu⟩ := metric_sub_potential h g
  refine ⟨(Complex.I / (2 * Real.pi : ℂ)) • dbar u,?_⟩
  rw [map_smul,← del_add_dbar,dbar_dbar,add_zero,← ddbar,hu]

variable [T2Space Y] [CompactSpace Y]

/-- Taking a metric root does not require an algebraic root of any
auxiliary bundle: only the already given `L` and the metric on `L^m`. -/
theorem metric_root {m : ℕ} (hm : 0 < m) (h : (frames (L ^ m)).HasMetric α) :
    ∃ β, (frames L).HasMetric β ∧ (m:ℂ) • β = α := by
  obtain ⟨ζ,_,hz⟩ := (frames L).metric
  obtain ⟨u,du,ru,e⟩ := metric_sub_potential h (metric_pow hz m)
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have real : bar ((m:ℂ)⁻¹ • u) = (m:ℂ)⁻¹ • u := by
    rw [bar_smul,ru,map_inv₀,map_natCast]
  refine ⟨_,hz.shift (du.smul _) real,?_⟩
  rw [ddbar_smul,e,smul_add,smul_inv_smul₀ hm',add_sub_cancel]

omit [CManifold Y] [T2Space Y] [CompactSpace Y] in
private theorem rescale_window {τ : KForm Y} {ζ : Form Y} {m : ℕ} {R r b : ℝ} {y : Y}
    (hm : 0 < m) (he : (m:ℂ) • α = -ζ + β) (p : Strict (-ζ + (R:ℂ) • τ.form))
    (q : StrictAt (β - (r:ℂ) • τ.form) y) (hlt : R + m*b < r) :
    StrictAt (α - (b:ℂ) • τ.form) y := by
  obtain ⟨n,e,h,g⟩ := q
  refine ⟨n,e,h,fun v hv => ?_⟩
  have h₁ := posCone_of (p e _ (e.map_source h)) v hv
  have h₂ := g v hv
  have h₃ := posCone_of (((strict_kform τ).smul (sub_pos.mpr hlt)) e _ (e.map_source h)) v hv
  have eq : (↑(m:ℝ):ℂ) • (α - (b:ℂ) • τ.form) =
      (-ζ + (R:ℂ) • τ.form) + (β - (r:ℂ) • τ.form) + (↑(r - (R + m*b)):ℂ) • τ.form := by
    rw [Complex.ofReal_natCast,smul_sub,he]
    push_cast; module
  have pos : 0 < (flat (((↑(m:ℝ):ℂ) • (α - (b:ℂ) • τ.form)).eval e.symm (e y)) v v).re := by
    rw [eq,eval_add,eval_add,flat_apply,map_add,map_add,Complex.add_re,Complex.add_re,
      ← flat_apply,← flat_apply,← flat_apply]
    exact add_pos (add_pos h₁ h₂) h₃
  rw [eval_smul,flat_apply,map_smul,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply] at pos
  exact pos_of_mul_pos_right pos (by positivity)

/-- An unbounded subsequence on `H * L^m` is enough. The fixed twist `H`
can be arbitrary, the global negative error `δ m` can be unbounded but
sublinear, and only the lower bound on `U` needs to be linear in `m`.
The output consists of genuine metrics on `L` itself. -/
theorem WindowApprox.of_twisted_sequence {H : HolLine Y} {τ : KForm Y}
    {x : Y} {U : Set Y} {a : ℝ} (hU : U ∈ 𝓝 x) (ha : 0 < a)
    {δ : ℕ → ℝ} (herr : Tendsto (fun m : ℕ => δ m / m) atTop (𝓝 0))
    (h : ∃ᶠ m : ℕ in atTop, ∃ β, (frames (H * L ^ m)).HasMetric β ∧ Above β τ (-(δ m)) ∧
      ∀ y ∈ U, StrictAt (β - (↑((m:ℝ)*a):ℂ) • τ.form) y) : WindowApprox L τ := by
  obtain ⟨ζ,_,hz⟩ := (frames H).metric
  have hi := Deng.SmoothMetric.inverse hz
  obtain ⟨R,hR⟩ := strict_large τ hi.choose_spec.curvature
  have ht : Tendsto (fun m : ℕ => R / (m:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,Pi.inv_apply] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop.const_mul R
  refine ⟨x,U,a/2,hU,half_pos ha,fun ε hε => ?_⟩
  have ev := ht.add herr
  rw [zero_add] at ev
  obtain ⟨m,⟨β,hβ,hg,hu⟩,hm,ht₁,ht₂⟩ := (h.and_eventually ((eventually_gt_atTop 0).and
    ((ht.eventually (gt_mem_nhds (half_pos ha))).and (ev.eventually (gt_mem_nhds hε))))).exists
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [← add_div,div_lt_iff₀ hmp] at ht₂
  rw [div_lt_iff₀ hmp] at ht₁
  have k := metric_mul hi hβ
  rw [← mul_assoc,inv_mul_cancel,one_mul] at k
  obtain ⟨α,hα,e⟩ := metric_root hm k
  refine ⟨α,hα,?_,fun y hy => rescale_window hm e hR (hu y hy) (by linarith only [ht₁])⟩
  apply strict_of_cover (hα.choose_spec.curvature.sub ((curvature_kform τ).smul (-ε)))
  intro y
  obtain ⟨n,c,hc⟩ := CManifold.exists_dim y
  exact rescale_window hm e hR ⟨n,c,hc,posCone_of (hg c _ (c.map_source hc))⟩
    (by linarith only [ht₂])

/-- Replacing one closed representative at a time in a product under Stokes. -/
theorem integral_pow_eq_of_exact (ha : Curvature α) (hb : Curvature β)
    (he : ∃ γ : Form Y, Form.d γ = α - β) (n : ℕ) :
    manifoldIntegral (α ^ n) = manifoldIntegral (β ^ n) := by
  obtain ⟨γ,hγ⟩ := he
  suffices h : ∀ η : Form Y, Form.d η = 0 →
      manifoldIntegral (η * α ^ n) = manifoldIntegral (η * β ^ n) by
    simpa using h 1 d_one
  induction n with
  | zero => simp
  | succ n ih =>
    intro η hη
    have hc : Form.d (β ^ n) = 0 := by
      clear ih
      induction n with
      | zero => rw [pow_zero,d_one]
      | succ n ih => rw [pow_succ,d_mul,ih,hb.closed,zero_mul,mul_zero,add_zero]
    have eq := manifoldIntegral_stokes (γ * (η * β ^ n))
    rw [d_mul,hγ,d_mul,hη,hc,zero_mul,mul_zero,add_zero,mul_zero,add_zero,
      sub_mul,map_sub,sub_eq_zero,← mul_assoc,← mul_assoc,
      (show α.HasDeg 2 from ha.type.deg).comm_even (by decide) η,
      (show β.HasDeg 2 from hb.type.deg).comm_even (by decide) η] at eq
    rw [pow_succ',pow_succ' β,← mul_assoc,ih _ (by rw [d_mul,hη,ha.closed,zero_mul,mul_zero,
      add_zero]),eq,mul_assoc]

/-- The top mass only depends on the line, also for an indefinite metric. -/
theorem metric_mass_eq (h : (frames L).HasMetric α) (g : (frames L).HasMetric β) (n : ℕ) :
    manifoldIntegral (α ^ n) = manifoldIntegral (β ^ n) :=
  integral_pow_eq_of_exact h.choose_spec.curvature g.choose_spec.curvature (metric_sub_exact h g) n

private theorem mass_continuous (ha : Curvature α) (β : Form Y) (n : ℕ) :
    Continuous (fun t : ℝ => (manifoldIntegral ((α + (t : ℂ) • β) ^ n)).re) := by
  have hc : Commute α β := (show α.HasDeg 2 from ha.type.deg).comm_even (by decide) β
  apply Complex.continuous_re.comp
  simp only [fun t : ℝ => (hc.smul_right (t : ℂ)).add_pow n,map_sum,smul_pow,
    mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul]
  apply continuous_finsetSum
  intro i _
  exact (Complex.continuous_ofReal.pow _).mul continuous_const

/-- Strict positivity of the *untwisted* top self-pairing. We do not take
limits of metrics or of their Monge–Ampère measures. Stokes moves the
varying representative back to a fixed one before the polynomial limit. -/
theorem WindowApprox.mass_pos {d : ℕ} {τ : KForm Y} (hd : PureDim Y (d+1))
    (hw : WindowApprox L τ) (hα : (frames L).HasMetric α) :
    0 < (manifoldIntegral (α ^ (d+1))).re := by
  obtain ⟨x,U,a,hU,ha,h⟩ := hw
  obtain ⟨c,hc,bound⟩ := window_mass hd τ hU
  have ht := (mass_continuous hα.choose_spec.curvature τ.form (d+1)).tendsto 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at ht
  refine lt_of_lt_of_le (show 0 < c * a^(d+1) by positivity)
    (ge_of_tendsto (ht.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_)
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  change 0 < t at ht
  obtain ⟨ξ,hξ,he,hu⟩ := h t ht
  have p : Strict (ξ + (t:ℂ) • τ.form) := by
    rw [← sub_neg_eq_add,← neg_smul,← Complex.ofReal_neg]
    exact @he
  have hτ := (curvature_kform τ).smul t
  let σ : KForm Y := ⟨_,(hξ.choose_spec.curvature.add hτ).closed,fun e z hz => p e z hz⟩
  have eq := integral_pow_eq_of_exact (hα.choose_spec.curvature.add hτ)
    (hξ.choose_spec.curvature.add hτ) (by rw [add_sub_add_right_eq_sub]; exact metric_sub_exact hα hξ)
    (d+1)
  rw [eq]
  refine (bound σ _ ha (fun y hy => ?_)).le
  obtain ⟨n,e,he,hp⟩ := hu y hy
  refine ⟨n,e,he,fun v hv => ?_⟩
  have h₁ := hp v hv
  have h₂ := posCone_of (((strict_kform τ).smul ht) e (e y) (e.map_source he)) v hv
  dsimp only [σ]
  rw [add_sub_right_comm,eval_add,flat_apply,map_add,Complex.add_re,← flat_apply,← flat_apply]
  exact add_pos h₁ h₂
end Invariance

section Pencil
open Analytic.Form
attribute [local instance] IsProjective.isProper
variable {Y : Type} [TopologicalSpace Y] [Plots Y]
  {τ : KForm Y} {α β : Form Y}

/-- The error used in the `m`th power is `1/m`, so just one fixed positive
form pays for it. The window is not used for the global inequality. -/
private theorem pay_error {m : ℕ} (hm : 0 < m) (hb : Strict (β - τ.form))
    (he : Above α τ (-(m : ℝ)⁻¹)) : Strict (β + (m : ℂ) • α) := by
  have p : Strict (α - (↑(-(m : ℝ)⁻¹) : ℂ) • τ.form) := @he
  have q := p.smul (show 0 < (m : ℝ) by exact_mod_cast hm)
  rw [Complex.ofReal_neg,Complex.ofReal_inv,Complex.ofReal_natCast,neg_smul,
    sub_neg_eq_add,smul_add,smul_inv_smul₀ (by exact_mod_cast hm.ne' : (m : ℂ) ≠ 0)] at q
  convert hb.add q using 1
  abel

/-- The same fixed twist does not deplete the lower bound on the window. -/
private theorem keep_window {m : ℕ} (hm : 0 < m) (hb : Strict (β - τ.form))
    {y : Y} {a : ℝ} (ha : StrictAt (α - (a : ℂ) • τ.form) y) :
    StrictAt (β + (m : ℂ) • α - ((↑m * a : ℝ) : ℂ) • τ.form) y := by
  have p : Strict β := by simpa only [sub_add_cancel] using hb.add (strict_kform τ)
  obtain ⟨n,e,he,h⟩ := ha
  refine ⟨n,e,he,fun v hv => ?_⟩
  rw [show β + (m : ℂ) • α - ((↑m * a : ℝ) : ℂ) • τ.form =
    β + (↑(m:ℝ) : ℂ) • (α - (a:ℂ) • τ.form) by push_cast; module,
    eval_add,eval_smul,flat_apply,map_add,map_smul,Complex.add_re,smul_eq_mul,
    Complex.re_ofReal_mul,← flat_apply,← flat_apply]
  exact add_pos (posCone_of (p e _ (e.map_source he)) v hv)
    (mul_pos (by exact_mod_cast hm) (h v hv))

variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]
    {L : X.X.Line} {ω : KForm X.ratPt} {d : ℕ}

/-- One algebraic twist, very ample for the entire pencil, with curvature
larger than the prescribed background. `L` itself need not be ample. -/
theorem uniform_twist (hw : Weak (X.holLine cxPt L) ω) :
    ∃ (H : X.X.Line) (ζ : Form X.ratPt), (frames (X.holLine cxPt H)).HasMetric ζ ∧
      Strict (ζ - ω.form) ∧ ∀ m : ℕ, (H * L ^ m).IsVeryAmple X.π := by
  have := QuasiCompact.compactSpace_of_compactSpace X.π
  obtain ⟨B,hB⟩ := generated_of_weak X cxPt hw
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  let P := i.lineMap (PSpace.O1 _)
  have hv : P.IsVeryAmple X.π := ⟨ι,inferInstance,i,inferInstance,.refl _⟩
  obtain ⟨τ,hτ⟩ := FS.reference (ι := ι)
  obtain ⟨_,hp⟩ := FS_properties X cxPt i hτ
  let κ := kform X cxPt i τ
  obtain ⟨ζ,c,hζ⟩ := (frames (X.holLine cxPt B)).metric
  obtain ⟨r,hr⟩ := strict_large κ (c.sub (curvature_kform ω))
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop r))).exists
  refine ⟨P ^ k * B,(k : ℂ) • κ.form + ζ,?_,?_,fun m => ?_⟩
  · rw [map_mul,map_pow]
    exact metric_mul (metric_pow hp k) hζ
  · have h := hr.add ((strict_kform κ).smul (sub_pos.mpr hk'))
    convert h using 1
    push_cast; module
  · rw [mul_assoc]
    exact (hv.pow hk).mul_globallyGenerated (hB m)

/-- **Analytic lower bound**, on very ample test lines. The metric may vary
with `m`, but neither `H` nor `c` does. No algebraic volume comparison here. -/
theorem WindowApprox.twisted_mass (hd : PureDim X.ratPt (d+1))
    (hw : WindowApprox (X.holLine cxPt L) ω) :
    ∃ (H : X.X.Line) (c : ℝ), H.IsVeryAmple X.π ∧ 0 < c ∧ ∀ m : ℕ, 0 < m →
      (H * L ^ m).IsVeryAmple X.π ∧ ∃ σ : KForm X.ratPt,
        (frames (X.holLine cxPt (H * L ^ m))).HasMetric σ.form ∧
        c * (m : ℝ)^(d+1) < (manifoldIntegral (σ.form^(d+1))).re := by
  obtain ⟨H,ζ,hζ,p,hv⟩ := uniform_twist X hw.weak
  obtain ⟨x,U,a,hU,ha,h⟩ := hw
  obtain ⟨b,hb,bound⟩ := window_mass hd ω hU
  refine ⟨H,b*a^(d+1),by simpa using hv 0,by positivity,fun m hm => ?_⟩
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨α,g,he,hu⟩ := h _ (inv_pos.mpr hm')
  have met : (frames (X.holLine cxPt (H * L ^ m))).HasMetric (ζ + (m : ℂ) • α) := by
    rw [map_mul,map_pow]
    exact metric_mul hζ (metric_pow g m)
  let σ : KForm X.ratPt := ⟨_,met.choose_spec.curvature.closed,
    fun e z hz => pay_error hm p he e z hz⟩
  refine ⟨hv m,σ,met,?_⟩
  rw [mul_assoc,mul_comm (a ^ _),← mul_pow]
  exact bound σ _ (mul_pos hm' ha) fun y hy => keep_window hm p (hu y hy)
end Pencil

section Comparison
attribute [local instance] IsProjective.isProper
variable (X : SchFT ℂ) [Smooth X.π] [IsProjective X.π]

/-- A one-sided comparison for a *single* metric on each test line. This
can in particular be checked using the metric of a projective embedding.
The constant may depend on `X` but not on the embedding. -/
def VeryAmpleVolumeBound (D : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ A : X.X.Line, A.IsVeryAmple X.π → ∀ μ : ℤ,
    Leading D (fun n => hd X.π (A ^ n)) μ → ∃ α : Form X.ratPt,
      (frames (X.holLine cxPt A)).HasMetric α ∧
        (manifoldIntegral (α ^ D)).re ≤ C * μ

/-- A more local alternative: comparison on just one pencil along an
unbounded subsequence. Positivity of the chosen metrics is immaterial. -/
def PencilBound (H L : X.X.Line) (D : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ᶠ m : ℕ in atTop, ∃ μ : ℤ,
    Leading D (fun n => hd X.π ((H * L ^ m) ^ n)) μ ∧ ∃ α : Form X.ratPt,
      (frames (X.holLine cxPt (H * L ^ m))).HasMetric α ∧
        (manifoldIntegral (α ^ D)).re ≤ C * μ

variable [IsIntegral X.X] {L : X.X.Line} {ω : KForm X.ratPt} {d : ℕ}

/-- For a calibrated pencil, one metric of positive top mass on the
original line suffices. There is no sign condition on its curvature. -/
theorem big_of_pencil_mass (hp : Numerical.Pure X.π (d+1)) {H : X.X.Line}
    (hh : H.IsVeryAmple X.π) (cmp : PencilBound X H L (d+1))
    {α : Form X.ratPt} (ha : (frames (X.holLine cxPt L)).HasMetric α)
    (hpos : 0 < (manifoldIntegral (α ^ (d+1))).re) : Big L := by
  obtain ⟨C,hC,hcmp⟩ := cmp
  obtain ⟨ζ,_,hz⟩ := (frames (X.holLine cxPt H)).metric
  let b := (manifoldIntegral (α ^ (d+1))).re/2
  have hb : 0 < b := half_pos hpos
  have ht := (mass_continuous ha.choose_spec.curvature ζ (d+1)).tendsto 0
  simp only [Complex.ofReal_zero,zero_smul,add_zero] at ht
  have ev := (ht.comp (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop).eventually_const_le
    (half_lt_self hpos)
  apply Morse.big_of_twisted_degrees hp hh (div_pos hb hC)
  refine (hcmp.and_eventually ((eventually_gt_atTop (0 : ℕ)).and ev)).mono ?_
  rintro m ⟨⟨μ,hμ,β,hβ,hle⟩,hm,hmass⟩
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : (frames (X.holLine cxPt (H * L ^ m))).HasMetric
      ((m:ℂ) • (α + (↑((m:ℝ)⁻¹) : ℂ) • ζ)) := by
    rw [map_mul,map_pow,smul_add,Complex.ofReal_inv,
      Complex.ofReal_natCast,smul_inv_smul₀ hm',add_comm]
    exact metric_mul hz (metric_pow ha m)
  rw [metric_mass_eq hβ hx (d+1),smul_pow,map_smul,smul_eq_mul,← Complex.ofReal_natCast,
    ← Complex.ofReal_pow,Complex.re_ofReal_mul] at hle
  refine ⟨μ,hμ,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hC,mul_comm (μ:ℝ),mul_comm b]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hle
  exact hmass

/-- The weak metric hypothesis is used solely to make the test pencil
very ample. One can test the mass on an unrelated metric of the same line. -/
theorem big_of_weak_mass (hp : Numerical.Pure X.π (d+1))
    (cmp : VeryAmpleVolumeBound X (d+1)) (hw : Weak (X.holLine cxPt L) ω)
    {α : Form X.ratPt} (ha : (frames (X.holLine cxPt L)).HasMetric α)
    (hpos : 0 < (manifoldIntegral (α ^ (d+1))).re) : Big L := by
  obtain ⟨H,_,_,_,hv⟩ := uniform_twist X hw
  apply big_of_pencil_mass X hp (H := H) (by simpa using hv 0) _ ha hpos
  obtain ⟨C,hC,h⟩ := cmp
  refine ⟨C,hC,Eventually.frequently (Eventually.of_forall fun m => ?_)⟩
  obtain ⟨μ,hμ⟩ := Morse.leading hp (hv m)
  exact ⟨μ,hμ,h _ (hv m) _ hμ⟩

/-- Conditional only on the stated Chern/Hilbert comparison besides the
geometric hypotheses. No positive lower bound away from the fixed window,
no control of the second mixed ratio and no ampleness of `L`. -/
theorem big_of_windowApprox (hp : Numerical.Pure X.π (d+1))
    (cmp : VeryAmpleVolumeBound X (d+1)) (hw : WindowApprox (X.holLine cxPt L) ω) :
    Big L := by
  obtain ⟨α,_,ha⟩ := (frames (X.holLine cxPt L)).metric
  exact big_of_weak_mass X hp cmp hw.weak ha
    (hw.mass_pos (d := d) (fun x => hp _ ▸ X.π.hasDim_an x) ha)

/-- Smooth semipositivity with one point of strict positivity. -/
theorem big_of_strictAt_volume (hp : Numerical.Pure X.π (d+1))
    (cmp : VeryAmpleVolumeBound X (d+1)) {α : Form X.ratPt}
    (hm : (frames (X.holLine cxPt L)).HasMetric α) (hs : Semipositive α)
    {x : X.ratPt} (hx : StrictAt α x) : Big L := by
  obtain ⟨ι,_,i,_⟩ := IsProjective.embedding (f := X.π)
  obtain ⟨ω,_⟩ := FS.reference (ι := ι)
  exact big_of_windowApprox X hp cmp (windowApprox_of_strictAt (kform X cxPt i ω) hm hs hx)
end Comparison
end Deng.SmoothMetric

namespace SelectedFrame.GriffithsPatch
open scoped TensorProduct
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate
open OAI.NumberTheory.Vojta.Geometry.Numerical
attribute [local instance] discreteGL discreteGL_spec IsProjective.isProper
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    (W : WindowCompletion P.O)
variable {d m : ℕ} {A E : W.T.X.Line} {τ : KForm W.T.ratPt}

/-- A purely algebraic endpoint with no curvature comparison assumption.
A single big upper model transfers to the actual marked family, even when
its boundary coefficients differ from the marked ones. -/
theorem baseBig_of_morse_growth (hg : BaseEstimate h W) (hm : 0 < m)
    (ha : UpperModel h W m A) (hp : Numerical.Pure W.T.π (d+1))
    {B : W.T.X.Line} (hb : B.IsVeryAmple W.T.π)
    (ht : ∀ K : ℤ, ∃ r : ℕ, 0 < r ∧ ∃ μ : ℤ,
      Leading (d+1) (fun n => hd W.T.π ((B * A ^ r) ^ n)) μ ∧ K * (r : ℤ)^d < μ) :
    BaseBig h W := by
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  have hbig := (Morse.big_of_superlinear_ratio hp hb ht).mul_eff (ha.eff h W (hN m))
  rw [mul_comm,div_mul_cancel] at hbig
  exact ⟨m,N m,hm,hN m,hbig⟩

/-- The regularizing twist `J'` need not have any positivity. Only the
separate testing line `B` is very ample. Comparison is needed on one
pencil, not simultaneously for all projective embeddings of the base. -/
theorem baseBig_of_twisted_sequence (hg : BaseEstimate h W) (hm : 0 < m)
    (ha : UpperModel h W m A) (hp : Numerical.Pure W.T.π (d+1))
    {B J' : W.T.X.Line} (hb : B.IsVeryAmple W.T.π) (cmp : PencilBound W.T B A (d+1))
    {x : W.T.ratPt} {U : Set W.T.ratPt} {a : ℝ} (hU : U ∈ 𝓝 x) (hpos : 0 < a)
    {δ : ℕ → ℝ} (herr : Tendsto (fun n : ℕ => δ n / n) atTop (𝓝 0))
    (hs : ∃ᶠ n : ℕ in atTop, ∃ β, (frames (W.T.holLine cxPt (J' * A ^ n))).HasMetric β ∧
      Above β τ (-(δ n)) ∧ ∀ y ∈ U, StrictAt (β - (↑((n:ℝ)*a):ℂ) • τ.form) y) :
    BaseBig h W := by
  simp only [map_mul,map_pow] at hs
  have hw := WindowApprox.of_twisted_sequence hU hpos herr hs
  obtain ⟨α,_,hα⟩ := (frames (W.T.holLine cxPt A)).metric
  have hmass := hw.mass_pos (d := d) (fun x => hp _ ▸ W.T.π.hasDim_an x) hα
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  have hbig := (big_of_pencil_mass W.T hp hb cmp hα hmass).mul_eff (ha.eff h W (hN m))
  rw [mul_comm,div_mul_cancel] at hbig
  exact ⟨m,N m,hm,hN m,hbig⟩

/-- One positive degree is enough. A rationally effective correction can
be removed before testing the window, not necessarily a boundary line. -/
theorem baseBig_of_windowApprox (hm : 0 < m) (ha : BasePower h W m A)
    (hp : Numerical.Pure W.T.π (d+1)) (cmp : VeryAmpleVolumeBound W.T (d+1))
    (he : QEff E) (hw : WindowApprox (W.T.holLine cxPt (A / E)) τ) : BaseBig h W := by
  have hb := (big_of_windowApprox W.T hp cmp hw).mul_qEff he
  rw [div_mul_cancel] at hb
  exact ⟨m,A,hm,ha,hb⟩

/-- In the smooth marked case even the one positive window and the global
semipositivity follow from the dense regular period locus. -/
theorem baseBig_of_smooth_volume (hm : 0 < m) {α : Form W.T.ratPt}
    (hs : SmoothMarked h W m A α) (hp : Numerical.Pure W.T.π (d+1))
    (cmp : VeryAmpleVolumeBound W.T (d+1)) : BaseBig h W := by
  obtain ⟨p⟩ := MetricCocycle.exists_off W.snc
  have : Nonempty W.T.ratPt := ⟨p.val⟩
  obtain ⟨y,hy⟩ := (hs.dense_strict h W hm).nonempty
  exact ⟨m,A,hm,hs.basePower h W,big_of_strictAt_volume W.T hp cmp (hs.hasMetric h W)
    (hs.semipositive h W hm) hy⟩

local notation "imagePt" => (W.j.pt : P.O.ratPt → W.T.ratPt)
open Analytic.Form

/-- A local comparison with the actual period Hessian. It is only a
one-sided approximation on `K`; the smooth metrics need not converge
elsewhere and may have arbitrarily large positive eigenvalues. -/
def GraphApproxOn (K : Set P.O.ratPt) (s : ℕ) (τ : KForm W.T.ratPt)
    (B : W.T.X.Line) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ α, (frames (W.T.holLine cxPt B)).HasMetric α ∧ Above α τ (-ε) ∧
    ∀ y ∈ K, ∀ j : Analytic.Chart P.O.ratPt W.T.ratPt, y ∈ j.source → ⇑j = W.j.pt →
      ∀ c : Analytic.Chart P.O.ratPt (Cn s), y ∈ c.source → ∀ v,
        r * graphDiagonal h c y v ≤ (flat (α.eval (j.symm.trans c).symm (c y)) v v).re +
          ε * (flat (τ.form.eval (j.symm.trans c).symm (c y)) v v).re

/-- A compact test set in the affine window can be fixed *before* choosing
the power, the model, the positive comparison factor or the tolerance.
In contrast, a moving point of contact would not give this conclusion. -/
theorem compact_graph_test {s : ℕ} (hd : PureDim W.T.ratPt s) (τ : KForm W.T.ratPt) :
    ∃ K : Set P.O.ratPt, IsCompact K ∧ (interior K).Nonempty ∧
      ∀ (B : W.T.X.Line) (r : ℝ), 0 < r → GraphApproxOn h W K s τ B r →
        WindowApprox (W.T.holLine cxPt B) τ := by
  obtain ⟨p,U,a,hU,ha,win⟩ := graph_window h W τ hd
  obtain ⟨_,⟨y,_,rfl⟩,hy⟩ := (regular_base_dense h W).inter_nhds_nonempty
    (show interior U ∈ 𝓝 p from interior_mem_nhds.mpr hU)
  have : LocallyCompactSpace P.O.ratPt := (W.j.isOpenEmbedding_pt cxPt).locallyCompactSpace
  obtain ⟨K,hK,hyK,hKU⟩ := exists_compact_subset
    (isOpen_interior.preimage (W.j.continuous_pt cxPt)) hy
  refine ⟨K,hK,⟨y,hyK⟩,fun B r hr g => ?_⟩
  have hV : imagePt '' K ∈ 𝓝 (imagePt y) :=
    (W.j.isOpenEmbedding_pt cxPt).image_mem_nhds.mpr (mem_interior_iff_mem_nhds.mp hyK)
  let b := (r * a)/3
  have hb : 0 < b := by unfold b; positivity
  refine ⟨_,_,b,hV,hb,fun ε hε => ?_⟩
  obtain ⟨α,hm,he,gl⟩ := g (min ε b) (lt_min hε hb)
  have paid : Above α τ (-ε) := by
    intro n e z hz
    by_cases le : ε ≤ b
    · rw [min_eq_left le] at he
      exact he e z hz
    rw [min_eq_right (not_le.mp le).le] at he
    have h' : Strict (α - (↑(-b) : ℂ) • τ.form) := @he
    have eq : α - (↑(-ε) : ℂ) • τ.form = α - (↑(-b) : ℂ) • τ.form +
        (↑(ε - b) : ℂ) • τ.form := by push_cast; module
    rw [eq]
    exact (h'.add ((strict_kform τ).smul (sub_pos.mpr (not_le.mp le)))) e z hz
  refine ⟨α,hm,paid,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨j,c,hj,ej,hc,hw⟩ := win x (interior_subset (hKU hx))
    let e := j.symm.trans c
    have hz : c x ∈ e.target :=
      ⟨c.map_source hc,show c.symm (c x) ∈ j.source by rwa [c.left_inv hc]⟩
    have eq : e.symm (c x) = imagePt x := by
      change j (c.symm (c x)) = _; rw [c.left_inv hc,ej]
    refine ⟨s,e,by rw [← eq]; exact e.map_target hz,fun v hv => ?_⟩
    rw [← eq,e.right_inv hz,eval_sub,eval_smul,flat_apply,map_sub,map_smul,
      Complex.sub_re,smul_eq_mul,Complex.re_ofReal_mul,← flat_apply,← flat_apply]
    have t := posCone_of (τ.positive e hz) v hv
    have q := (mul_le_mul_of_nonneg_left (hw v) hr.le).trans (gl x hx j hj ej c hc v)
    have q' := mul_le_mul_of_nonneg_right (min_le_right ε b) t.le
    rw [← mul_assoc,show r * a = 3*b by unfold b; ring] at q
    change 0 < (flat (α.eval e.symm (c x)) v v).re - b * (flat (τ.form.eval e.symm (c x)) v v).re
    change 3*b * (flat (τ.form.eval e.symm (c x)) v v).re ≤
      (flat (α.eval e.symm (c x)) v v).re + min ε b * (flat (τ.form.eval e.symm (c x)) v v).re at q
    linarith only [q,q',mul_pos hb t]

/-- Conditional passage from the actual logarithmic estimate to `BaseBig`.
Only an upper model in a single degree is needed on the selected compactum.
Neither the analytic regularisation nor the Chern/Hilbert inequality is
silently extracted from `BaseEstimate`. -/
theorem baseEstimate_graph_volume (hg : BaseEstimate h W) (hp : Numerical.Pure W.T.π (d+1))
    (τ : KForm W.T.ratPt) :
    ∃ K : Set P.O.ratPt, IsCompact K ∧ (interior K).Nonempty ∧
      ∀ (m : ℕ) (B : W.T.X.Line) (r : ℝ), 0 < m → UpperModel h W m B → 0 < r →
        GraphApproxOn h W K (d+1) τ B r → VeryAmpleVolumeBound W.T (d+1) → BaseBig h W := by
  have hd : PureDim W.T.ratPt (d+1) := fun x => hp _ ▸ W.T.π.hasDim_an x
  obtain ⟨K,hK,hi,ht⟩ := compact_graph_test h W hd τ
  refine ⟨K,hK,hi,fun m B r hm hb hr ha cmp => ?_⟩
  obtain ⟨N,hN,-⟩ := baseFamily h W hg
  have hbig := (big_of_windowApprox W.T hp cmp (ht B r hr ha)).mul_eff (hb.eff h W (hN m))
  rw [mul_comm,div_mul_cancel] at hbig
  exact ⟨m,N m,hm,hN m,hbig⟩
end SelectedFrame.GriffithsPatch

#print axioms Deng.SmoothMetric.Morse.leading
#print axioms Deng.SmoothMetric.Morse.loss
#print axioms Deng.SmoothMetric.Morse.big_of_survival
#print axioms Deng.SmoothMetric.Morse.big_of_leading_bound
#print axioms Deng.SmoothMetric.Morse.big_of_morse
#print axioms Deng.SmoothMetric.Morse.big_of_superlinear_ratio
#print axioms Deng.SmoothMetric.Morse.big_of_twisted_degrees
#print axioms Deng.SmoothMetric.eval_pow_mono
#print axioms Deng.SmoothMetric.windowApprox_of_strictAt
#print axioms Deng.SmoothMetric.window_mass
#print axioms Deng.SmoothMetric.metric_sub_potential
#print axioms Deng.SmoothMetric.metric_sub_exact
#print axioms Deng.SmoothMetric.metric_root
#print axioms Deng.SmoothMetric.WindowApprox.of_twisted_sequence
#print axioms Deng.SmoothMetric.integral_pow_eq_of_exact
#print axioms Deng.SmoothMetric.metric_mass_eq
#print axioms Deng.SmoothMetric.WindowApprox.mass_pos
#print axioms Deng.SmoothMetric.uniform_twist
#print axioms Deng.SmoothMetric.WindowApprox.twisted_mass
#print axioms Deng.SmoothMetric.big_of_pencil_mass
#print axioms Deng.SmoothMetric.big_of_weak_mass
#print axioms Deng.SmoothMetric.big_of_windowApprox
#print axioms Deng.SmoothMetric.big_of_strictAt_volume
#print axioms SelectedFrame.GriffithsPatch.baseBig_of_morse_growth
#print axioms SelectedFrame.GriffithsPatch.baseBig_of_twisted_sequence
#print axioms SelectedFrame.GriffithsPatch.baseBig_of_windowApprox
#print axioms SelectedFrame.GriffithsPatch.baseBig_of_smooth_volume
#print axioms SelectedFrame.GriffithsPatch.compact_graph_test
#print axioms SelectedFrame.GriffithsPatch.baseEstimate_graph_volume

end Positive.Active
end
