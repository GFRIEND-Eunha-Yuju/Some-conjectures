import TestMoving

/-! Cartier curve tests, self-intersection and stripping fixed components.
All cones and degrees below are the OAI ones, with no chosen intersection form. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
namespace Positive.Active.Deng.SatSingular.Surface44
attribute [local instance] IsProjective.isProper
variable {X : Scheme.{0}} (π : X ⟶ Sp ℂ) [IsProjective π]
  {t u : Numerical.Test X} {B L : X.Line} {s a : X.Raw}

/-- A Cartier ideal of a test curve supplies its actual line and equation. -/
theorem cut_of_cartier (h : t.i.ker.IsCartier) : ∃ B s, Cut t.i B s := by
  obtain ⟨B,s,hr,he⟩ := h.exists_line
  exact ⟨B,s,⟨hr,he⟩,fun x ↦ isRegular_iff_mem_nonZeroDivisors.mpr
    ((h.principal x).of_le_span (he x).le)⟩

include π in
/-- Nonvanishing on the test, including a singular integral curve, gives
nonnegative intersection. -/
theorem nonneg_of_restriction (ha : L.Reg a) (hn : t.i.rawMap a ≠ 0) :
    0 ≤ (numClass L).val t := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective (t.i ≫ π) := IsProjective.comp ..
  change 0 ≤ (degree (t.i.lineMap L) : ℝ)
  rw [degree_eq_zeros (t.i ≫ π) t.dim (ha.pull t.i) hn]
  positivity

/-- Actual division of sections, not just a dimension inequality. -/
theorem divide_section (hc : Cut t.i B s) (ha : L.Reg a) (hz : t.i.rawMap a = 0) :
    ∃ b : X.Raw, (L / B).Reg b ∧ a = s * b := by
  have := t.closed
  have hd (x : X) : s x ∣ a x := by
    by_cases hx : x ∈ Set.range t.i
    · obtain ⟨y,rfl⟩ := hx
      rw [← Ideal.mem_span_singleton, ← hc.stalk, t.i.stalk_ker]
      exact congrFun hz y
    · exact ((hc.unit_iff x).mpr hx).dvd
  choose b hb using hd
  have eq : a = s * b := funext hb
  refine ⟨b,hc.reg.div (fun x ↦ isRegular_iff_mem_nonZeroDivisors.mp (hc.regular x)) ?_,eq⟩
  rwa [mul_div_cancel, ← eq]

variable [IsIntegral X]
include π in
/-- Stripping the fixed curve stops: minimize a nonzero section germ for
strict divisibility in the noetherian local ring at one point of the curve. -/
theorem strip (hc : Cut t.i B s) (h : Eff L) :
    ∃ n : ℕ, Eff (L / B ^ n) ∧ 0 ≤ (numClass (L / B ^ n)).val t := by
  have := t.closed
  have := t.integral
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let x := t.i (genericPoint t.C)
  have hnu : ¬ IsUnit (s x) := fun hu ↦ (hc.unit_iff x).mp hu ⟨_, rfl⟩
  let T := {z : X.Os x | z ≠ 0 ∧ ∃ (n : ℕ) (a : X.Raw), (L / B ^ n).Reg a ∧ a x = z}
  obtain ⟨a,ha,y,hy⟩ := h
  have hne : a x ≠ 0 := (reg_ne_zero_iff ha x).mp (fun e ↦ hy.ne_zero (congrFun e y))
  obtain ⟨_, ⟨hn, n, a, ha, rfl⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min T
    ⟨a x,hne,0,a,by simpa using ha,rfl⟩
  have h0 := (reg_ne_zero_iff ha x).mpr hn
  refine ⟨n,⟨a,ha,_,gen_unit_of_ne ha h0⟩,nonneg_of_restriction π ha ?_⟩
  intro hz
  obtain ⟨b,hb,he⟩ := divide_section hc ha hz
  have he' : a x = b x * s x := (congrFun he x).trans (mul_comm _ _)
  have hn' : b x ≠ 0 := left_ne_zero_of_mul (by rwa [← he'])
  exact hmin (b x) ⟨hn',n+1,b,by rwa [pow_succ, ← div_div],rfl⟩ ⟨hn',_,hnu,he'⟩

/-- The actual evaluation coordinate on numerical space. -/
def ev (t : Numerical.Test X) : NOne X →ₗ[ℝ] ℝ :=
  (LinearMap.proj t).comp (NOne X).subtype

include π in
/-- An effective line splits numerically into a nonnegative multiple of
this curve and an effective remainder meeting it nonnegatively. -/
theorem split_eff (hc : Cut t.i B s) (h : Eff L) :
    ∃ (r : ℝ) (M : X.Line), 0 ≤ r ∧ Eff M ∧ 0 ≤ ev t (numClass M) ∧
      numClass L = numClass M + r • numClass B := by
  obtain ⟨n,he,hn⟩ := strip π hc h
  refine ⟨n,_,by positivity,he,hn,?_⟩
  rw [numClass_div π, numClass_pow π, Nat.cast_smul_eq_nsmul, sub_add_cancel]

include π in
/-- Negative intersection with any pseudo-effective class forces negative
self-intersection, without assuming the pseudo-effective class is rational. -/
theorem self_neg (hc : Cut t.i B s) {z : NOne X} (hz : z ∈ pseudoeffective X)
    (hneg : z.val t < 0) : (numClass B).val t < 0 := by
  by_contra! hb
  refine hneg.not_ge (nonneg_of_pseudoeffective (F := ev t) ?_ hz)
  intro L hL
  obtain ⟨r,M,hr,_,hm,e⟩ := split_eff π hc hL
  rw [e,map_add,map_smul,smul_eq_mul]
  exact add_nonneg hm (mul_nonneg hr hb)

omit [IsIntegral X] in
/-- A linear endomorphism taking effective generators into the effective
cone preserves its closure for the *numerical* topology. -/
theorem preserves_pe (P : NOne X →ₗ[ℝ] NOne X)
    (hp : ∀ M, Eff M → P (numClass M) ∈ effCone X) :
    Set.MapsTo P (pseudoeffective X) (pseudoeffective X) := by
  let : TopologicalSpace (NOne X) := numericalTopology _
  have hcont : Continuous P := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro F
    exact (continuous_apply (F.comp P)).comp (continuous_induced_dom
      (f := fun x : NOne X => fun g : NOne X →ₗ[ℝ] ℝ => g x))
  suffices h : Set.MapsTo P (effCone X) (effCone X) from h.closure hcont
  intro z hz
  change P z ∈ effCone X
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨_, he, rfl⟩ := hx; exact hp _ he
  | zero => rw [map_zero]; exact (effCone X).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (effCone X).add_mem hx hy
  | smul c x _ hx =>
    change P ((c : ℝ) • x) ∈ effCone X
    rw [map_smul]
    exact (effCone X).smul_mem c.prop hx

/-- Projection along the curve class to its degree-zero hyperplane. -/
def proj (t : Numerical.Test X) (B : X.Line) : NOne X →ₗ[ℝ] NOne X :=
  LinearMap.id - ((ev t (numClass B))⁻¹ • ev t).smulRight (numClass B)

omit [IsIntegral X] in
theorem proj_eq (z : NOne X) : proj t B z =
    z - (ev t z / ev t (numClass B)) • numClass B := by
  simp only [proj, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

include π in
/-- For a negative curve the projection preserves the entire pseudo-effective
cone. In particular this eliminates the forced component even on the boundary. -/
theorem proj_pe (hc : Cut t.i B s) (hb : ev t (numClass B) < 0) :
    Set.MapsTo (proj t B) (pseudoeffective X) (pseudoeffective X) := by
  have hB : Eff B := ⟨s,hc.reg,_,gen_unit_of_ne hc.reg (fun e ↦
    (hc.regular (genericPoint X)).ne_zero (congrFun e _))⟩
  apply preserves_pe
  intro L hL
  obtain ⟨r,M,_,he,hm,e⟩ := split_eff π hc hL
  have hk : proj t B (numClass B) = 0 := by
    rw [proj_eq,div_self hb.ne,one_smul,sub_self]
  rw [e,map_add,map_smul,hk,smul_zero,add_zero,proj_eq,sub_eq_add_neg,← neg_smul (ev t (numClass M) / ev t (numClass B)) (numClass B)]
  exact (effCone X).add_mem (Submodule.subset_span ⟨_,he,rfl⟩)
    ((effCone X).smul_mem (neg_nonneg.mpr (div_nonpos_of_nonneg_of_nonpos hm hb.le))
      (Submodule.subset_span ⟨_,hB,rfl⟩))

include π in
/-- Numerical elimination with the explicit, strictly positive coefficient. -/
theorem eliminate (hc : Cut t.i B s) {z : NOne X} (hz : z ∈ pseudoeffective X)
    (hneg : z.val t < 0) :
    (numClass B).val t < 0 ∧ ∃ r : ℝ, 0 < r ∧
      z - r • numClass B ∈ pseudoeffective X ∧ (z - r • numClass B).val t = 0 := by
  have hb : ev t (numClass B) < 0 := self_neg π hc hz hneg
  refine ⟨hb,ev t z / ev t (numClass B),div_pos_of_neg_of_neg hneg hb,?_,?_⟩
  · rw [← proj_eq]; exact proj_pe π hc hb hz
  · change ev t (z - _ • numClass B) = 0
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hb.ne,sub_self]

include π in
/-- At every point, even a singularity of the curve, its stalk kernel is
height one: map the local point to the fraction field of the curve stalk. -/
theorem ker_height (hd : topologicalKrullDim X = 2) (y : t.C) :
    (RingHom.ker (t.i.mapOs y)).height = 1 := by
  have := t.integral
  have := t.closed
  let j := algebraMap (t.C.Os y) (FractionRing (t.C.Os y))
  have hj : Function.Injective j := IsFractionRing.injective ..
  let q := (t.C.ptOs y).map j
  have hq : Order.coheight q.support = 0 := by
    unfold q
    rw [Scheme.Hom.coheight_ptOs_map, Ideal.height_eq_zero_iff_eq_bot]
    exact (RingHom.injective_iff_ker_eq_bot j).mp hj
  have hy := (t.i ≫ π).height_add_coheight_of_irreducible q.support
  rw [t.dim,hq,add_zero] at hy
  have hy' : Order.height q.support = 1 := WithBot.coe_eq_coe.mp hy
  have hx := π.height_add_coheight_of_irreducible (t.i q.support)
  rw [hd,t.i.height_of_isClosedImmersion,hy'] at hx
  have h2 : 1 + Order.coheight (t.i q.support) = 2 := WithBot.coe_eq_coe.mp hx
  have hc : Order.coheight (t.i q.support) = 1 := by
    have eq : 1 + Order.coheight (t.i q.support) = 1 + 1 := h2.trans (by norm_num)
    exact le_antisymm ((ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp eq.le)
      ((ENat.add_le_add_iff_left (by simp : (1 : ℕ∞) ≠ ⊤)).mp eq.ge)
  have hk : RingHom.ker (j.comp (t.i.mapOs y)) = RingHom.ker (t.i.mapOs y) := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply,← map_zero j,hj.eq_iff]
  rw [← hk,← Scheme.Hom.coheight_ptOs_map,← Scheme.pt.map_map,← Scheme.pt_ptOs,
    ← Scheme.pt.pt_map,Scheme.pt.support_pt]
  exact hc

include π in
/-- No extra Cartier hypothesis on test curves of a smooth integral surface. -/
theorem surface_cartier [Smooth π] (hd : topologicalKrullDim X = 2) (t : Numerical.Test X) :
    t.i.ker.IsCartier := by
  have := t.integral
  have := t.closed
  have := LocallyOfFiniteType.isLocallyNoetherian π
  refine ⟨fg _,fun x ↦ ?_⟩
  by_cases hx : x ∈ Set.range t.i
  · obtain ⟨y,rfl⟩ := hx
    have := π.isRegularLocalRing (t.i y)
    have := IsRegularLocalRing.uniqueFactorizationMonoid (X.Os (t.i y))
    have hh := ker_height π (t := t) hd y
    have := RingHom.ker_isPrime (t.i.mapOs y)
    have hp := UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hh
    obtain ⟨a,ha⟩ := hp.principal
    rw [t.i.stalk_ker]
    refine ⟨a,mem_nonZeroDivisors_of_ne_zero ?_,ha⟩
    intro hz
    have h0 := Ideal.height_eq_zero_iff_eq_bot.mpr (ha.trans (Ideal.span_singleton_eq_bot.mpr hz))
    exact zero_ne_one (h0.symm.trans hh)
  · refine ⟨1,one_mem _,?_⟩
    rw [Ideal.span_singleton_one]
    exact not_not.mp fun hn ↦ hx ((t.i.mem_support_ker _).mp
      ((mem_support_iff_stalk_ne_top _).mpr hn))

/-- First contact with the closed cone along a very ample ray. -/
def ray (D A : X.Line) (r : ℝ) : NOne X := numClass D + r • numClass A

theorem first_contact {D A : X.Line} (ha : A.IsVeryAmple π)
    (hbad : numClass D ∉ pseudoeffective X) :
    ∃ r : ℝ, 0 < r ∧ ray D A r ∈ pseudoeffective X ∧
      ∀ q : ℝ, 0 ≤ q → q < r → ray D A q ∉ pseudoeffective X := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨n,he,_⟩ := ((ample_of_very ha).big.eventually_eff_big D).exists
  let T := {q : ℝ | 0 ≤ q ∧ ray D A q ∈ pseudoeffective X}
  have hn : T.Nonempty := by
    refine ⟨n,by positivity,?_⟩
    have hm := mem_of_eff_smul _ he 1 zero_le_one
    rw [one_smul,numClass_mul π,numClass_pow π,add_comm] at hm
    simpa only [ray,Nat.cast_smul_eq_nsmul] using hm
  have hc : IsClosed T := by
    let : TopologicalSpace (NOne X) := numericalTopology _
    have hr : Continuous (ray D A) := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro F
      change Continuous (fun q : ℝ ↦ F (numClass D + q • numClass A))
      simp only [map_add,map_smul,smul_eq_mul]
      fun_prop
    exact isClosed_Ici.inter ((show IsClosed (pseudoeffective X) from isClosed_closure).preimage hr)
  have hl := hc.isLeast_csInf hn ⟨0,fun _ h ↦ h.1⟩
  refine ⟨_,lt_of_le_of_ne hl.1.1 ?_,hl.1.2,fun q hq hlt hm ↦ hlt.not_ge (hl.2 ⟨hq,hm⟩)⟩
  intro e
  have h := hl.1.2
  rw [← e,ray,zero_smul,add_zero] at h
  exact hbad h

omit [IsIntegral X] in
theorem ample_pos {A : X.Line} (ha : A.IsVeryAmple π) (t : Numerical.Test X) :
    0 < ev t (numClass A) := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective (t.i ≫ π) := IsProjective.comp ..
  change 0 < (degree (t.i.lineMap A) : ℝ)
  exact_mod_cast degree_pos (t.i ≫ π) t.dim (ha.pull_immersion t.i)

/-- If the proposed implication fails, the first pseudo-effective class along
*each* very ample ray dominates a positive ample multiple away from the same
proper closed set. Every negative test there is an exceptional negative curve
and can be projected out. No pseudo-effectivity of the original dual is used. -/
theorem moving_obstruction [Smooth π] (hd : topologicalKrullDim X = 2)
    {S A : X.Line} (hm : NonpositiveOnMoving X S) (ha : A.IsVeryAmple π)
    (hbad : numClass S⁻¹ ∉ pseudoeffective X) :
    ∃ (E : Set X) (r : ℝ), IsClosed E ∧ Eᶜ.Nonempty ∧ 0 < r ∧
      ray S⁻¹ A r ∈ pseudoeffective X ∧
      (∀ q : ℝ, 0 ≤ q → q < r → ray S⁻¹ A q ∉ pseudoeffective X) ∧
      (∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E →
        0 < r * ev t (numClass A) ∧ r * ev t (numClass A) ≤ ev t (ray S⁻¹ A r)) ∧
      (∀ t : Numerical.Test X, ev t (ray S⁻¹ A r) < 0 → Set.range t.i ⊆ E ∧
        ∃ (B : X.Line) (s : X.Raw), Cut t.i B s ∧ ev t (numClass B) < 0 ∧
          ∃ c : ℝ, 0 < c ∧ ray S⁻¹ A r - c • numClass B ∈ pseudoeffective X ∧
            ev t (ray S⁻¹ A r - c • numClass B) = 0) := by
  obtain ⟨E,hE,hne,hcurve⟩ := hm
  obtain ⟨r,hr,hz,hmin⟩ := first_contact π ha hbad
  have hpos (t : Numerical.Test X) (ho : ¬ Set.range t.i ⊆ E) :
      0 < r * ev t (numClass A) ∧ r * ev t (numClass A) ≤ ev t (ray S⁻¹ A r) := by
    refine ⟨mul_pos hr (ample_pos π ha t),?_⟩
    rw [ray,← one_div S,numClass_div π,numClass_one π,map_add,map_sub,map_zero,
      map_smul,smul_eq_mul]
    exact le_add_of_nonneg_left (sub_nonneg.mpr (hcurve t ho))
  refine ⟨E,r,hE,hne,hr,hz,hmin,hpos,?_⟩
  intro t ht
  obtain ⟨B,s,hc⟩ := cut_of_cartier (t := t) (surface_cartier π hd t)
  refine ⟨?_,B,s,hc,eliminate π hc hz ht⟩
  by_contra ho
  exact ht.not_ge ((hpos t ho).1.le.trans (hpos t ho).2)

omit [IsIntegral X] in
/-- The mixed second difference evaluates the curve coordinate. This uses
only eventual restriction and the curve Hilbert difference, also for L = B. -/
theorem mixed {A : X.Line} (ha : A.IsVeryAmple π) (hc : Cut t.i B s) (L : X.Line) :
    ∀ᶠ n : ℤ in atTop,
      hd π (A ^ n * (L * B)) - hd π (A ^ n * L) - (hd π (A ^ n * B) - hd π (A ^ n)) =
        degree (t.i.lineMap L) := by
  have := t.integral
  have := t.closed
  have := IsProjective.of_isClosedImmersion t.i
  have : IsProjective (t.i ≫ π) := IsProjective.comp ..
  filter_upwards [hc.eventually ha (L * B), hc.eventually ha B,
      eventually_degree (t.i ≫ π) t.dim (ha.pull_immersion t.i) (t.i.lineMap B) (t.i.lineMap L)]
    with n h₁ h₂ h₃
  rw [← mul_assoc, mul_div_cancel_right] at h₁
  rw [mul_div_cancel_right] at h₂
  rw [← mul_assoc,h₁,h₂,mul_right_comm (A ^ n) L B,map_mul,map_mul,map_zpow]
  exact h₃

omit [IsIntegral X] in
include π in
/-- Symmetry includes the case of two choices of equation for the same curve. -/
theorem symmetric (hc : Cut t.i B s) (hu : Cut u.i L a) :
    (numClass L).val t = (numClass B).val u := by
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨n,h₁,h₂⟩ := ((mixed π ha hc L).and (mixed π ha hu B)).exists
  rw [mul_comm B L] at h₂
  change (degree (t.i.lineMap L) : ℝ) = (degree (u.i.lineMap B) : ℝ)
  exact_mod_cast (show degree (t.i.lineMap L) = degree (u.i.lineMap B) by omega)

omit [IsIntegral X] in
include π in
/-- A distinct test not contained in this curve meets it nonnegatively. -/
theorem off_diagonal (hc : Cut t.i B s) (ho : ¬ Set.range u.i ⊆ Set.range t.i) :
    0 ≤ (numClass B).val u := by
  have := t.closed
  have := u.integral
  obtain ⟨_,⟨y,rfl⟩,hy⟩ := Set.not_subset.mp ho
  apply nonneg_of_restriction π hc.reg
  intro hz
  exact ((hc.unit_iff _).mpr hy).map (u.i.mapOs y) |>.ne_zero (congrFun hz y)

include π in
/-- Every supporting functional at z kills each forced component separately. -/
theorem face_vanish (hc : Cut t.i B s) {z : NOne X} (hz : z ∈ pseudoeffective X)
    (hneg : z.val t < 0) {F : NOne X →ₗ[ℝ] ℝ}
    (hF : ∀ v ∈ pseudoeffective X, 0 ≤ F v) (hf : F z = 0) : F (numClass B) = 0 := by
  obtain ⟨_,r,hr,hm,_⟩ := eliminate π hc hz hneg
  have h := hF _ hm
  rw [map_sub,hf,map_smul,smul_eq_mul,sub_nonneg] at h
  have he : Eff B := ⟨s,hc.reg,_,gen_unit_of_ne hc.reg (fun e ↦
    (hc.regular (genericPoint X)).ne_zero (congrFun e _))⟩
  have hb := hF _ (mem_of_eff_smul _ he 1 zero_le_one)
  rw [one_smul] at hb
  exact le_antisymm (le_of_not_gt fun hp ↦ h.not_gt (mul_pos hr hp)) hb

include π in
/-- Moving nonpositivity by itself cannot test the self-intersection:
the inverse of every cut line passes the moving tests. -/
theorem moving_inverse_cut (hc : Cut t.i B s) : NonpositiveOnMoving X B⁻¹ := by
  have := t.closed
  have hne : (Set.range t.i)ᶜ.Nonempty := by
    exact ⟨genericPoint X,(hc.unit_iff _).mp (gen_unit_of_ne hc.reg
      (fun e ↦ (hc.regular (genericPoint X)).ne_zero (congrFun e _)))⟩
  refine ⟨Set.range t.i,t.i.isClosedEmbedding.isClosed_range,hne,fun u hu ↦ ?_⟩
  change ev u (numClass B⁻¹) ≤ 0
  rw [← one_div B,numClass_div π,numClass_one π,map_sub,map_zero,sub_nonpos]
  exact off_diagonal π hc hu

/-- The remaining geometric input can be localized to *pseudo-effective*
classes with a uniform ample lower bound off one closed subset. Only an
arbitrarily small positive step back along the ample ray is needed. -/
theorem of_boundary_step [Smooth π] (hd : topologicalKrullDim X = 2)
    {S A : X.Line} (hm : NonpositiveOnMoving X S) (ha : A.IsVeryAmple π)
    (step : ∀ (z : NOne X) (E : Set X) (r : ℝ), z ∈ pseudoeffective X →
      IsClosed E → Eᶜ.Nonempty → 0 < r →
      (∀ t : Numerical.Test X, ¬ Set.range t.i ⊆ E → r * ev t (numClass A) ≤ ev t z) →
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ z - δ • numClass A ∈ pseudoeffective X) :
    numClass S⁻¹ ∈ pseudoeffective X := by
  by_contra hb
  obtain ⟨E,r,hE,hn,hr,hz,hmin,hpos,_⟩ := moving_obstruction π hd hm ha hb
  obtain ⟨δ,hδ,hle,hpe⟩ := step _ E r hz hE hn hr (fun t ho ↦ (hpos t ho).2)
  apply hmin (r - δ) (sub_nonneg.mpr hle) (sub_lt_self _ hδ)
  rw [ray,sub_smul r δ (numClass A),← add_sub_assoc]
  exact hpe

#print axioms surface_cartier
#print axioms eliminate
#print axioms moving_obstruction
#print axioms symmetric
#print axioms off_diagonal
#print axioms face_vanish
#print axioms moving_inverse_cut
#print axioms of_boundary_step
end Positive.Active.Deng.SatSingular.Surface44
end
