import WordCriterion

/-!
# Transverse circles from analytic orders

An analytic coordinate on the transverse disc is a power times a unit. On a
common small circle the units deform to their values at the basepoint. This
identifies the based homotopy class and gives the parameter space needed by
`BoundaryModel.TransversePath` without specifying a monomial loop in advance.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry
open Q478.Cover Q478.Cover.BoundaryInertia Metric
open scoped unitInterval Topology ENat

namespace Positive
noncomputable section

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

namespace TransverseOrders

variable {n : ℕ} {φ : Fin n → ℂ → ℂ} {R s : ℝ} {r : ℕ}

/-- One positively oriented turn. -/
def turn : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t.val)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

/-- Circle in the transverse parameter, based at the positive real radius. -/
def circle (s : ℝ) : Path (s : ℂ) s where
  toFun t := s * (turn t : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp
  target' := by simp

theorem norm_circle (hs : 0 < s) (t : I) : ‖circle s t‖ = s := by
  change ‖(s : ℂ) * (turn t : ℂ)‖ = _
  simp [abs_of_pos hs]

theorem order_prod (ha : ∀ i, AnalyticAt ℂ (φ i) 0) (S : Finset (Fin n)) :
    analyticOrderAt (∏ i ∈ S, φ i) 0 = ∑ i ∈ S, analyticOrderAt (φ i) 0 := by
  induction S using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      analyticOrderAt_mul (ha i) (S.analyticAt_prod fun j _ ↦ ha j), ih]

/-- One finite order bound on a product implies finiteness of every coordinate
order and the full numerical inequality for the transverse witness. -/
theorem orders_of_product (ha : ∀ i, AnalyticAt ℂ (φ i) 0)
    (hb : analyticOrderAt (∏ i, φ i) 0 ≤ (r : ℕ∞)) :
    (∀ i, analyticOrderAt (φ i) 0 ≠ ⊤) ∧ (∑ i, analyticOrderNatAt (φ i) 0) ≤ r := by
  rw [order_prod ha] at hb
  have hf (i : Fin n) : analyticOrderAt (φ i) 0 ≠ ⊤ := by
    have h := (Finset.single_le_sum (f := fun j ↦ analyticOrderAt (φ j) 0)
      (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans hb
    exact (lt_of_le_of_lt h (ENat.natCast_lt_top r)).ne
  refine ⟨hf, ?_⟩
  have h : ((∑ i, analyticOrderNatAt (φ i) 0 : ℕ) : ℕ∞) ≤ r := by
    rw [Nat.cast_sum]
    simpa only [Nat.cast_analyticOrderNatAt (hf _)] using hb
  exact_mod_cast h

/-- A transverse local equation suffices for the bound. The omitted analytic
factor `g` may vanish, allowing a subfamily of the boundary coordinates. -/
theorem product_bound_of_equation (ha : ∀ i, AnalyticAt ℂ (φ i) 0)
    {g v u : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hv : AnalyticAt ℂ v 0)
    (hv0 : v 0 = 0) (hd : deriv v 0 ≠ 0) (hu : AnalyticAt ℂ u 0) (hu0 : u 0 ≠ 0)
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), (∏ i, φ i z) * g z = v z ^ r * u z) :
    analyticOrderAt (∏ i, φ i) 0 ≤ (r : ℕ∞) := by
  have h : (∏ i, φ i) * g =ᶠ[𝓝 (0 : ℂ)] v ^ r * u := by
    filter_upwards [he] with z hz
    simpa only [Pi.mul_apply, Pi.pow_apply, Finset.prod_apply] using hz
  have e := analyticOrderAt_congr h
  rw [analyticOrderAt_mul (Finset.univ.analyticAt_prod fun i _ ↦ ha i) hg,
    analyticOrderAt_mul (hv.pow r) hu, analyticOrderAt_pow hv,
    hv.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hv0 hd,
    hu.analyticOrderAt_eq_zero.mpr hu0, add_zero, nsmul_eq_mul, mul_one] at e
  exact le_trans le_self_add e.le

/-- Reparametrization computes the common exponent from the order of `τ`.
The identity is local. For a zero germ `analyticOrderNatAt` takes the value zero. -/
theorem orders_of_composition {ψ : Fin n → ℂ → ℂ} {τ : ℂ → ℂ}
    (hψ : ∀ i, AnalyticAt ℂ (ψ i) 0) (hτ : AnalyticAt ℂ τ 0) (h0 : τ 0 = 0)
    (he : ∀ i, φ i =ᶠ[𝓝 (0 : ℂ)] ψ i ∘ τ) (i : Fin n) :
    analyticOrderNatAt (φ i) 0 = analyticOrderNatAt (ψ i) 0 * analyticOrderNatAt τ 0 := by
  have hψ' : AnalyticAt ℂ (ψ i) (τ 0) := h0.symm ▸ hψ i
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr (he i), hψ'.analyticOrderAt_comp hτ]
  simp [h0, ENat.toNat_mul]

/-- A common disc on which the analytic units are nonvanishing. We retain
uniform control even when the radial factor and unit vary independently. -/
structure OrderDisc (φ : Fin n → ℂ → ℂ) (R : ℝ) where
  ε : ℝ
  pos : 0 < ε
  le : ε ≤ R
  unit : Fin n → ℂ → ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (unit i) (ball 0 ε)
  nz : ∀ i z, z ∈ ball (0 : ℂ) ε → unit i z ≠ 0
  factor : ∀ i z, z ∈ ball (0 : ℂ) ε → φ i z = z ^ analyticOrderNatAt (φ i) 0 * unit i z
  small : ∀ i w z, w ∈ ball (0 : ℂ) ε → z ∈ ball (0 : ℂ) ε →
    ‖w ^ analyticOrderNatAt (φ i) 0 * unit i z‖ < R

/-- The radius works simultaneously for all coordinates, including coordinates
of order zero. -/
theorem exists_orderDisc (ha : ∀ i, AnalyticAt ℂ (φ i) 0)
    (hf : ∀ i, analyticOrderAt (φ i) 0 ≠ ⊤) (hR : 0 < R)
    (h0 : ∀ i, ‖φ i 0‖ < R) : Nonempty (OrderDisc φ R) := by
  choose g hg hn he using fun i ↦ (ha i).analyticOrderAt_ne_top.mp (hf i)
  have hall : ∀ᶠ p : ℂ × ℂ in 𝓝 (0, 0), ∀ i,
      AnalyticAt ℂ (g i) p.2 ∧ g i p.2 ≠ 0 ∧
      φ i p.2 = p.2 ^ analyticOrderNatAt (φ i) 0 * g i p.2 ∧
      ‖p.1 ^ analyticOrderNatAt (φ i) 0 * g i p.2‖ < R := by
    refine eventually_all.mpr fun i ↦ ?_
    have hfac : ∀ᶠ z in 𝓝 (0 : ℂ), φ i z = z ^ analyticOrderNatAt (φ i) 0 * g i z := by
      simpa only [EventuallyEq, sub_zero, smul_eq_mul] using he i
    have hc : ContinuousAt (fun p : ℂ × ℂ ↦ ‖p.1 ^ analyticOrderNatAt (φ i) 0 * g i p.2‖)
        (0, 0) :=
      ((continuousAt_fst.pow _).mul ((hg i).continuousAt.comp (f := Prod.snd)
        continuousAt_snd)).norm
    have hb : ‖(0 : ℂ) ^ analyticOrderNatAt (φ i) 0 * g i 0‖ < R :=
      hfac.self_of_nhds ▸ h0 i
    have hs : Tendsto Prod.snd (𝓝 ((0 : ℂ), (0 : ℂ))) (𝓝 0) := continuousAt_snd
    exact (hs.eventually (hg i).eventually_analyticAt).and
      ((hs.eventually ((hg i).continuousAt.eventually_ne (hn i))).and
        ((hs.eventually hfac).and (hc.eventually (gt_mem_nhds hb))))
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp hall
  have hpair {w z : ℂ} (hw : w ∈ ball (0 : ℂ) (min ε R))
      (hz : z ∈ ball (0 : ℂ) (min ε R)) : dist (w, z) (0, 0) < ε := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨(mem_ball.mp hw).trans_le (min_le_left _ _),
      (mem_ball.mp hz).trans_le (min_le_left _ _)⟩
  exact ⟨⟨min ε R, lt_min hε hR, min_le_right _ _, g,
    fun i _ hz ↦ (hh (hpair hz hz) i).1,
    fun i _ hz ↦ (hh (hpair hz hz) i).2.1,
    fun i _ hz ↦ (hh (hpair hz hz) i).2.2.1,
    fun i _ _ hw hz ↦ (hh (hpair hw hz) i).2.2.2⟩⟩

namespace OrderDisc

variable (D : OrderDisc φ R)

theorem contractible : ContractibleSpace (ball (0 : ℂ) D.ε) :=
  (convex_ball (0 : ℂ) D.ε).contractibleSpace ⟨0, mem_ball_self D.pos⟩

def base (hs : 0 < s) (h : s < D.ε) : ball (0 : ℂ) D.ε :=
  ⟨s, by simpa [mem_ball, dist_zero_right, abs_of_pos hs] using h⟩

/-- The radial variable stays in a contractible space even though the projected
coordinates lie in punctured discs. -/
def parameter (hs : 0 < s) (h : s < D.ε) : Path (D.base hs h) (D.base hs h) := by
  have hc (t : I) : circle s t ∈ ball (0 : ℂ) D.ε := by
    rw [mem_ball, dist_zero_right, norm_circle hs]
    exact h
  exact ⟨⟨fun t ↦ ⟨_, hc t⟩, (circle s).continuous.subtype_mk hc⟩,
    Subtype.ext (circle s).source, Subtype.ext (circle s).target⟩

/-- Free the angular variable while retaining the unit on the whole disc. -/
def coordinate (s : ℝ) (i : Fin n) : C((ball (0 : ℂ) D.ε) × Circle, ℂ) where
  toFun p := (s : ℂ) ^ analyticOrderNatAt (φ i) 0 * D.unit i p.1.val * (p.2 : ℂ)
  continuous_toFun := by
    have hu : Continuous (fun z : ball (0 : ℂ) D.ε ↦ D.unit i z.val) :=
      continuousOn_iff_continuous_domRestrict.mp (D.analytic i).continuousOn
    exact (continuous_const.mul (hu.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)

theorem coordinate_ne (hs : 0 < s) (i : Fin n) (z : ball (0 : ℂ) D.ε) (θ : Circle) :
    D.coordinate s i (z, θ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.ne'))
    (D.nz i z z.property)) θ.coe_ne_zero

theorem coordinate_lt (hs : 0 < s) (h : s < D.ε) (i : Fin n)
    (z : ball (0 : ℂ) D.ε) (θ : Circle) : ‖D.coordinate s i (z, θ)‖ < R := by
  change ‖(s : ℂ) ^ analyticOrderNatAt (φ i) 0 * D.unit i z * (θ : ℂ)‖ < R
  rw [norm_mul, Circle.norm_coe, mul_one]
  exact D.small i _ _ (D.base hs h).property z.property

theorem at_base (hs : 0 < s) (h : s < D.ε) (i : Fin n) (θ : Circle) :
    D.coordinate s i (D.base hs h, θ) = φ i s * (θ : ℂ) := by
  rw [D.factor i (s : ℂ) (D.base hs h).property]
  rfl

theorem at_turn (hs : 0 < s) (h : s < D.ε) (i : Fin n) (t : I) :
    D.coordinate s i (D.parameter hs h t, turn t ^ analyticOrderNatAt (φ i) 0) =
      φ i (circle s t) := by
  rw [D.factor i (circle s t) (D.parameter hs h t).property]
  let k := analyticOrderNatAt (φ i) 0
  change (s : ℂ) ^ k * D.unit i (circle s t) * ((turn t : ℂ) ^ k) =
    ((s : ℂ) * (turn t : ℂ)) ^ k * D.unit i (circle s t)
  rw [mul_pow, mul_right_comm]

/-- Actual based homotopy inside the punctured coordinate disc. In particular
the coordinate winds as the positive turn raised to its analytic order. -/
theorem homotopic_power (hs : 0 < s) (h : s < D.ε) (i : Fin n) :
    ∃ (b : {z : ℂ // z ≠ 0 ∧ ‖z‖ < R}) (p q : Path b b),
      (∀ t, (p t).val = φ i (circle s t)) ∧
      (∀ t, (q t).val = φ i s * (turn t : ℂ) ^ analyticOrderNatAt (φ i) 0) ∧
      p.Homotopic q := by
  let := D.contractible
  let f : C((ball (0 : ℂ) D.ε) × Circle, {z : ℂ // z ≠ 0 ∧ ‖z‖ < R}) :=
    ⟨fun x ↦ ⟨D.coordinate s i x, D.coordinate_ne hs i x.1 x.2, D.coordinate_lt hs h i x.1 x.2⟩,
      (D.coordinate s i).continuous.subtype_mk _⟩
  let τ : Path (1 : Circle) 1 := ⟨⟨fun t ↦ turn t ^ analyticOrderNatAt (φ i) 0,
    turn.continuous.pow _⟩, by simp, by simp⟩
  have hh : ((D.parameter hs h).prod τ).Homotopic ((Path.refl (D.base hs h)).prod τ) :=
    ⟨Path.Homotopic.prodHomotopy (SimplyConnectedSpace.paths_homotopic _ _).some
      (Path.Homotopy.refl _)⟩
  exact ⟨_, _, _, D.at_turn hs h i, fun t ↦ D.at_base hs h i (τ t), hh.map f⟩

end OrderDisc

/-- All sufficiently small positive radii work simultaneously. -/
theorem eventually_homotopic_powers (ha : ∀ i, AnalyticAt ℂ (φ i) 0)
    (hf : ∀ i, analyticOrderAt (φ i) 0 ≠ ⊤) (hR : 0 < R) (h0 : ∀ i, ‖φ i 0‖ < R) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, ∃ (b : {z : ℂ // z ≠ 0 ∧ ‖z‖ < R}) (p q : Path b b),
      (∀ t, (p t).val = φ i (circle s t)) ∧
      (∀ t, (q t).val = φ i s * (turn t : ℂ) ^ analyticOrderNatAt (φ i) 0) ∧
      p.Homotopic q := by
  obtain ⟨D⟩ := exists_orderDisc ha hf hR h0
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds D.pos)]
    with s hs h i
  exact D.homotopic_power hs h i

section Axes

variable {X P G : Type} [TopologicalSpace X] [TopologicalSpace P] [Group G]
    {ρ : P → X} {T : Fin n → G} {Q : FiniteImage G}
    {a b : (Fin n → Circle) → X}

/-- Only the endpoint rule on a single torus. Path existence is automatic for
a covering. -/
def AxisAction (ρ : P → X) (T : Fin n → G) (Q : FiniteImage G)
    (a : (Fin n → Circle) → X) : Prop :=
  ∃ (g : G) (F : (ρ ⁻¹' {a 1}) → Q.carrier),
    ∀ (i : Fin n) (x y : ρ ⁻¹' {a 1}) (l : Path x.val y.val),
      (∀ t, ρ (l t) = a (loopPath (axisLoop turn i) t)) →
        F y = Q.map (g * T i * g⁻¹) * F x

theorem AxisAction.realize (ha : AxisAction ρ T Q a) (cov : IsCoveringMap ρ)
    (hc : Continuous a) :
    ∃ (g : G) (F : (ρ ⁻¹' {a 1}) → Q.carrier), ∀ (i : Fin n) (x : ρ ⁻¹' {a 1}),
      ∃ (y : ρ ⁻¹' {a 1}) (l : Path x.val y.val),
        (∀ t, ρ (l t) = a (fun j ↦ if j = i then turn t else 1)) ∧
        F y = Q.map (g * T i * g⁻¹) * F x := by
  obtain ⟨g, F, he⟩ := ha
  refine ⟨g, F, fun i x ↦ ?_⟩
  let p := (loopPath (axisLoop turn i)).map hc
  obtain ⟨l, hl, h0⟩ := cov.exists_path_lifts p.toContinuousMap x.val
    (p.source.trans (show ρ x.val = a 1 from x.property).symm)
  let y : ρ ⁻¹' {a 1} := ⟨l 1, (congrFun hl 1).trans p.target⟩
  let q : Path x.val y.val := ⟨l, h0, rfl⟩
  exact ⟨y, q, congrFun hl, he i x y q (congrFun hl)⟩

/-- Pull the labels back along the basepoint track. A lifted square transports
the endpoint rule for each generator even though the basepoint moves. -/
theorem AxisAction.of_homotopy (hb : AxisAction ρ T Q b) (cov : IsCoveringMap ρ)
    (H : C(I × (Fin n → Circle), X)) (h0 : ∀ θ, H (0, θ) = a θ)
    (h1 : ∀ θ, H (1, θ) = b θ) : AxisAction ρ T Q a := by
  obtain ⟨g, F, he⟩ := hb
  let p : C(I, X) := ⟨fun t ↦ H (t, 1), by fun_prop⟩
  have start (x : ρ ⁻¹' {a 1}) : p 0 = ρ x.val :=
    (h0 1).trans (show ρ x.val = a 1 from x.property).symm
  let tr (x : ρ ⁻¹' {a 1}) : ρ ⁻¹' {b 1} :=
    ⟨cov.liftPath p x.val (start x) 1,
      (congrFun (cov.liftPath_lifts p x.val (start x)) 1).trans (h1 1)⟩
  refine ⟨g, F ∘ tr, ?_⟩
  intro i x y l hl
  let γ := loopPath (axisLoop turn i)
  let K : C(I × I, X) := ⟨fun v ↦ H (v.1, γ v.2), by fun_prop⟩
  have hk (t : I) : K (0, t) = ρ (l t) := (h0 (γ t)).trans (hl t).symm
  let L := cov.liftHomotopy K l.toContinuousMap hk
  have hL (u t : I) : ρ (L (u, t)) = H (u, γ t) :=
    congrFun (cov.liftHomotopy_lifts K l.toContinuousMap hk) (u, t)
  have edge (t : I) (z : ρ ⁻¹' {a 1}) (ht : γ t = 1) (hz : l t = z.val) :
      L (1, t) = (tr z).val := by
    have h : (fun u ↦ L (u, t)) = cov.liftPath p z.val (start z) := by
      apply cov.eq_liftPath_iff (start z) |>.mpr
      refine ⟨by fun_prop, funext fun u ↦ ?_, (cov.liftHomotopy_zero K l.toContinuousMap hk t).trans hz⟩
      exact (hL u t).trans (congrArg (fun θ ↦ H (u, θ)) ht)
    exact congrFun h 1
  let q : Path (tr x).val (tr y).val := ⟨⟨fun t ↦ L (1, t), by fun_prop⟩,
    edge 0 x γ.source l.source, edge 1 y γ.target l.target⟩
  exact he i (tr x) (tr y) q fun t ↦ (hL 1 t).trans (h1 (γ t))

/-- One unrestricted disc for tangential variation, and punctured coordinate
discs for the boundary. -/
def punctured (R : ℝ) : Set ℂ := {z | z ≠ 0 ∧ ‖z‖ < R}

def domain (n : ℕ) (R : ℝ) : Set (ℂ × (Fin n → ℂ)) :=
  {v | ‖v.1‖ < R ∧ ∀ i, v.2 i ∈ punctured R}

def torus (χ : ℂ × (Fin n → ℂ) → X) (v : ℂ × (Fin n → ℂ))
    (θ : Fin n → Circle) : X := χ (v.1, fun i ↦ v.2 i * (θ i : ℂ))

/-- Interpolate radii and arguments separately to avoid crossing a coordinate
hyperplane. The two arguments are sampled only at fixed endpoints. -/
private def polar (z w : ℂ) : Path z w where
  toFun t := (((1 - t.val) * ‖z‖ + t.val * ‖w‖ : ℝ) : ℂ) *
    (Circle.exp ((1 - t.val) * z.arg + t.val * w.arg) : ℂ)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]
  target' := by simp [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]

private theorem polar_mem {z w : ℂ} (hz : z ∈ punctured R) (hw : w ∈ punctured R)
    (t : I) : polar z w t ∈ punctured R := by
  have he : (1 - t.val) * ‖z‖ + t.val * ‖w‖ ∈ Set.Ioo 0 R :=
    (convex_Ioo (0 : ℝ) R) ⟨norm_pos_iff.mpr hz.1, hz.2⟩ ⟨norm_pos_iff.mpr hw.1, hw.2⟩
      (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have he' : ‖polar z w t‖ = (1 - t.val) * ‖z‖ + t.val * ‖w‖ := by
    change ‖(((1 - t.val) * ‖z‖ + t.val * ‖w‖ : ℝ) : ℂ) *
      (Circle.exp ((1 - t.val) * z.arg + t.val * w.arg) : ℂ)‖ = _
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos he.1]
  exact ⟨norm_pos_iff.mp (he'.symm ▸ he.1), he'.symm ▸ he.2⟩

/-- It suffices to label the axes at one reference torus anywhere in the
punctured chart. No compatible system of labels for shrinking circles is needed. -/
theorem AxisAction.on_torus {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n R))
    (cov : IsCoveringMap ρ) {v w : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n R)
    (hw : w ∈ domain n R) (hb : AxisAction ρ T Q (torus χ w)) :
    AxisAction ρ T Q (torus χ v) := by
  let f : I × (Fin n → Circle) → ℂ × (Fin n → ℂ) := fun p ↦
    ((1 - p.1.val) • v.1 + p.1.val • w.1, fun i ↦ polar (v.2 i) (w.2 i) p.1 * (p.2 i : ℂ))
  have hm (p : I × (Fin n → Circle)) : f p ∈ domain n R := by
    refine ⟨?_, fun i ↦ ?_⟩
    · have h := (convex_ball (0 : ℂ) R)
        (show v.1 ∈ ball (0 : ℂ) R by simpa [mem_ball] using hv.1)
        (show w.1 ∈ ball (0 : ℂ) R by simpa [mem_ball] using hw.1)
        (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)
      simpa [mem_ball, f] using h
    · have h := polar_mem (hv.2 i) (hw.2 i) p.1
      exact ⟨mul_ne_zero h.1 (p.2 i).coe_ne_zero, by simpa [f] using h.2⟩
  have hf : Continuous f := by unfold f; fun_prop
  let H : C(I × (Fin n → Circle), X) := ⟨χ ∘ f, hc.comp_continuous hf hm⟩
  apply hb.of_homotopy cov H
  · intro θ
    simp [H, f, torus]
  · intro θ
    simp [H, f, torus]

end Axes

namespace OrderDisc

variable {X : Type} [TopologicalSpace X] (D : OrderDisc φ R)
    {χ : ℂ × (Fin n → ℂ) → X}

/-- Let all angular coordinates vary freely, with the regular factors evaluated
at the common transverse parameter. -/
def family (hs : 0 < s) (h : s < D.ε) (hc : ContinuousOn χ (domain n R)) :
    C((ball (0 : ℂ) D.ε) × (Fin n → Circle), X) := by
  let f : (ball (0 : ℂ) D.ε) × (Fin n → Circle) → ℂ × (Fin n → ℂ) :=
    fun p ↦ (p.1.val, fun i ↦ D.coordinate s i (p.1, p.2 i))
  have hf : Continuous f := by unfold f; fun_prop
  refine ⟨χ ∘ f, hc.comp_continuous hf fun p ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · exact (mem_ball_zero_iff.mp p.1.property).trans_le D.le
  · exact ⟨D.coordinate_ne hs i _ _, D.coordinate_lt hs h i _ _⟩

theorem family_base (hs : 0 < s) (h : s < D.ε) (hc : ContinuousOn χ (domain n R)) :
    (fun θ ↦ D.family hs h hc (D.base hs h, θ)) = torus χ (s, fun i ↦ φ i s) := by
  funext θ
  exact congrArg (fun v ↦ χ ((s : ℂ), v)) (funext fun i ↦ D.at_base hs h i (θ i))

theorem family_turn (hs : 0 < s) (h : s < D.ε) (hc : ContinuousOn χ (domain n R)) (t : I) :
    D.family hs h hc (D.parameter hs h t, fun i ↦ turn t ^ analyticOrderNatAt (φ i) 0) =
      χ (circle s t, fun i ↦ φ i (circle s t)) :=
  congrArg (fun v ↦ χ (circle s t, v)) (funext fun i ↦ D.at_turn hs h i t)

/-- In the target of the chart the projected loop represents the ordered
product of meridians with exponents given by the analytic orders. -/
theorem meridian_class (hs : 0 < s) (h : s < D.ε) (hc : ContinuousOn χ (domain n R)) :
    let f := D.family hs h hc
    let u := D.base hs h
    ∃ p : Path (f (u, 1)) (f (u, 1)),
      (∀ t, p t = χ (circle s t, fun i ↦ φ i (circle s t))) ∧
      FundamentalGroup.fromPath (.mk p) =
        word (meridians f u turn) (fun i ↦ analyticOrderNatAt (φ i) 0) := by
  let := D.contractible
  intro f u
  let a := fun i ↦ analyticOrderNatAt (φ i) 0
  let w := word (axisLoop turn) a
  let γ := loopPath w
  let p := ((D.parameter hs h).prod γ).map f.continuous
  refine ⟨p, fun t ↦ ?_, ?_⟩
  · have eq : γ t = fun i ↦ turn t ^ a i := by
      simpa only [pow_one, mul_one] using axisLoop_word turn a 1 t
    change f (D.parameter hs h t, γ t) = _
    rw [eq]
    exact D.family_turn hs h hc t
  · have hh : ((D.parameter hs h).prod γ).Homotopic ((Path.refl u).prod γ) :=
      ⟨Path.Homotopic.prodHomotopy (SimplyConnectedSpace.paths_homotopic _ _).some
        (Path.Homotopy.refl _)⟩
    have eq : Path.Homotopic.Quotient.mk p =
        .mk (((Path.refl u).prod γ).map f.continuous) :=
      Path.Homotopic.Quotient.eq.mpr (hh.map f)
    rw [eq]
    let ι : C((Fin n → Circle), X) := f.comp ⟨fun v ↦ (u, v), by fun_prop⟩
    change FundamentalGroup.map ι 1 (loopClass _ (word (axisLoop turn) a)) = _
    rw [map_word, map_word]
    rfl

theorem base_mem (hs : 0 < s) (h : s < D.ε) :
    ((s : ℂ), fun i ↦ φ i s) ∈ domain n R := by
  refine ⟨(mem_ball_zero_iff.mp (D.base hs h).property).trans_le D.le, fun i ↦ ?_⟩
  have hn := D.coordinate_ne hs i (D.base hs h) 1
  have ht := D.coordinate_lt hs h i (D.base hs h) 1
  rw [D.at_base hs h, Circle.coe_one, mul_one] at hn ht
  exact ⟨hn, ht⟩

end OrderDisc

theorem circle_mem (hs : 0 < s) (h : s < R) (t : I) : circle s t ∈ punctured R :=
  ⟨norm_pos_iff.mp (by rw [norm_circle hs]; exact hs), by rw [norm_circle hs]; exact h⟩

/-- The punctured transverse parametrization supplies a closed path upstairs. -/
def transverseCircle {P : Type} [TopologicalSpace P] {f : ℂ → P}
    (hf : ContinuousOn f (punctured R)) (hs : 0 < s) (h : s < R) : Path (f s) (f s) :=
  ⟨⟨f ∘ circle s, hf.comp_continuous (circle s).continuous (circle_mem hs h)⟩,
    congrArg f (circle s).source, congrArg f (circle s).target⟩

theorem small_circle {p : ℂ → Prop} (hp : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p z) (hR : 0 < R) :
    ∃ s : ℝ, 0 < s ∧ s < R ∧ ∀ t : I, p (circle s t) := by
  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  obtain ⟨s, hs, h⟩ := exists_between (lt_min hR hε)
  obtain ⟨hR', hε'⟩ := lt_min_iff.mp h
  refine ⟨s, hs, hR', fun t ↦ hh ?_ (circle_mem hs hR' t).1⟩
  rwa [dist_zero_right, norm_circle hs]

end TransverseOrders

namespace BoundaryModel
open TransverseOrders

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ}
    {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X}
    {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G}
    {Q : FiniteImage G} {r : ℕ} {M : BoundaryModel (D := D) p a U Y E}

/-- A transverse germ in a coordinate chart. The first argument of the chart
allows tangential motion. The coordinates are ordinary analytic germs, with no
chosen factorization, radius of a loop, angular parametrization or path lifts. -/
structure AnalyticTransverse (M : BoundaryModel (D := D) p a U Y E) (n : ℕ) where
  O : SchFT ℂ
  j : O ⟶ Y
  ρ : M.A ⟶ O
  openBase : IsOpenImmersion j.hom
  finite : IsFinite ρ.hom
  etale : Etale ρ.hom
  square : M.v ≫ ρ ≫ j = M.w ≫ M.μ
  R : ℝ
  pos : 0 < R
  φ : Fin n → ℂ → ℂ
  analytic : ∀ i, AnalyticAt ℂ (φ i) 0
  center : ∀ i, ‖φ i 0‖ < R
  chart : ℂ × (Fin n → ℂ) → O.ratPt
  chart_cont : ContinuousOn chart (domain n R)
  arc : ℂ → M.C.ratPt
  arc_cont : ContinuousOn arc (punctured R)
  projects : ∀ᶠ z in 𝓝[≠] (0 : ℂ),
    M.μ.pt (M.w.pt (arc z)) = j.pt (chart (z, fun i ↦ φ i z))

namespace AnalyticTransverse

variable {c : L} (P : AnalyticTransverse M (k c))

/-- The only monodromy computation required is for one reference torus. -/
def Labels (P : AnalyticTransverse M (k c)) (T : (l : L) → Fin (k l) → G)
    (Q : FiniteImage G) : Prop :=
  ∃ v ∈ domain (k c) P.R, AxisAction P.ρ.pt (T c) Q (torus P.chart v)

/-- Factor the actual orders as `b i * e`, keeping a common return exponent
when one is known. The weight bound comes from the product of the germs. -/
theorem exists_path_of_orders (hb : analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞))
    (hl : P.Labels T Q) (b : Fin (k c) → ℕ) (e : ℕ)
    (ho : ∀ i, analyticOrderNatAt (P.φ i) 0 = b i * e) :
    ∃ d : TransversePath M T Q r, d.e = e ∧ word (T d.c) d.a = word (T c) b ∧
      word (T d.c) (fun i ↦ d.a i * d.e) = word (T c) (fun i ↦ b i * e) := by
  obtain ⟨hf, hle⟩ := orders_of_product P.analytic hb
  obtain ⟨B⟩ := exists_orderDisc P.analytic hf P.pos P.center
  obtain ⟨s, hs, h, hproj⟩ := small_circle P.projects B.pos
  have := B.contractible
  have := P.finite
  have := P.etale
  have cov : IsCoveringMap (P.ρ.pt : M.A.ratPt → P.O.ratPt) := P.ρ.finCovering_pt.covering
  let f := B.family hs h P.chart_cont
  let u := B.base hs h
  obtain ⟨v, hv, hax⟩ := hl
  have hax' : AxisAction P.ρ.pt (T c) Q (fun θ ↦ f (u, θ)) := by
    rw [show (fun θ ↦ f (u, θ)) = _ from B.family_base hs h P.chart_cont]
    exact hax.on_torus P.chart_cont cov (B.base_mem hs h) hv
  obtain ⟨g, F, ha⟩ := hax'.realize cov (by fun_prop)
  have hw : (∑ i, b i) * e ≤ r := by
    rw [Finset.sum_mul]
    simpa only [ho] using hle
  have hform (t : I) : M.μ.pt (M.w.pt (P.arc (circle s t))) =
      P.j.pt (f (B.parameter hs h t, fun i ↦ turn t ^ (b i * e))) := by
    refine (hproj t).trans (congrArg P.j.pt ?_)
    simpa only [ho] using (B.family_turn hs h P.chart_cont t).symm
  refine ⟨{ O := P.O, j := P.j, ρ := P.ρ, openBase := P.openBase, finite := P.finite,
            etale := P.etale, square := P.square, B := Circle, H := ball (0 : ℂ) B.ε,
            c := c, a := b, e := e, le := hw, f := f, u := u, η := B.parameter hs h,
            γ := turn, z := P.arc s, δ := transverseCircle P.arc_cont hs (h.trans_le B.le),
            formula := hform, g := g, F := F, axis := ha }, rfl, rfl, rfl⟩

/-- The original ordered product uses the coordinates before reparametrization.
The transverse reparametrization supplies the return exponent. -/
theorem exists_path_of_composition (hb : analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞))
    (hl : P.Labels T Q) {ψ : Fin (k c) → ℂ → ℂ} {τ : ℂ → ℂ}
    (hψ : ∀ i, AnalyticAt ℂ (ψ i) 0) (hτ : AnalyticAt ℂ τ 0) (h0 : τ 0 = 0)
    (he : ∀ i, P.φ i =ᶠ[𝓝 (0 : ℂ)] ψ i ∘ τ) :
    ∃ d : TransversePath M T Q r,
      word (T d.c) d.a ^ d.e = word (T c) (fun i ↦ analyticOrderNatAt (ψ i) 0) ^
        analyticOrderNatAt τ 0 := by
  obtain ⟨d, hd, hw, _⟩ := P.exists_path_of_orders hb hl _ _ (orders_of_composition hψ hτ h0 he)
  exact ⟨d, by rw [hd, hw]⟩

/-- The order of the image of the original ordered product divides the order
of the transverse reparametrization. Only finiteness of the coordinate orders
is needed here. No weight bound or commutativity in `G` is required. -/
theorem orderOf_dvd_order_of_composition (hf : ∀ i, analyticOrderAt (P.φ i) 0 ≠ ⊤)
    (hl : P.Labels T Q) {ψ : Fin (k c) → ℂ → ℂ} {τ : ℂ → ℂ}
    (hψ : ∀ i, AnalyticAt ℂ (ψ i) 0) (hτ : AnalyticAt ℂ τ 0) (h0 : τ 0 = 0)
    (he : ∀ i, P.φ i =ᶠ[𝓝 (0 : ℂ)] ψ i ∘ τ) :
    orderOf (Q.map (word (T c) (fun i ↦ analyticOrderNatAt (ψ i) 0))) ∣
      analyticOrderNatAt τ 0 := by
  have hb : analyticOrderAt (∏ i, P.φ i) 0 ≤
      ((∑ i, analyticOrderNatAt (P.φ i) 0 : ℕ) : ℕ∞) := by
    rw [order_prod P.analytic, Nat.cast_sum]
    simp only [Nat.cast_analyticOrderNatAt (hf _), le_refl]
  obtain ⟨d, hw⟩ := P.exists_path_of_composition hb hl hψ hτ h0 he
  obtain ⟨z, hz⟩ := d.toLift.closed
  have hd : Q.map (word (T d.c) d.a ^ d.e) = 1 := by
    change Q.map (word (T d.c) d.toLift.a ^ d.toLift.e) = 1
    simpa using hz.fixed_all d.toLift.F Q.map d.toLift.g (T d.c) d.toLift.equivariant 1 1
  rwa [orderOf_dvd_iff_pow_eq_one, ← map_pow, ← hw]

/-- All exponents may be read off directly, without a common ramification
parameter or a prior choice of primitive word. -/
theorem exists_path (hb : analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞))
    (hl : P.Labels T Q) :
    ∃ d : TransversePath M T Q r, word (T d.c) (fun i ↦ d.a i * d.e) =
      word (T c) (fun i ↦ analyticOrderNatAt (P.φ i) 0) := by
  obtain ⟨d, _, _, hw⟩ := P.exists_path_of_orders hb hl
    (fun i ↦ analyticOrderNatAt (P.φ i) 0) 1 (fun i ↦ (mul_one _).symm)
  exact ⟨d, by simpa only [mul_one] using hw⟩

/-- The nontriviality check can use the vanishing of a coordinate at the
centre, without knowing any of its derivatives or its exact positive order. -/
theorem word_ne_one_of_character (hb : analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞))
    (χ : Subgroup.closure (Set.range (T c)) →* Multiplicative ℤ)
    (hs : ∀ i, 0 ≤ (χ (localGenerator (T c) i)).toAdd)
    (hp : ∃ i, P.φ i 0 = 0 ∧ 0 < (χ (localGenerator (T c) i)).toAdd) :
    word (T c) (fun i ↦ analyticOrderNatAt (P.φ i) 0) ≠ 1 := by
  obtain ⟨i, hi, hχ⟩ := hp
  have hf := (orders_of_product P.analytic hb).1 i
  have hpos : 0 < analyticOrderNatAt (P.φ i) 0 := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact ((P.analytic i).analyticOrderAt_ne_zero.mpr hi) (by
      rw [← Nat.cast_analyticOrderNatAt hf, hz, Nat.cast_zero])
  intro hz
  exact infinite_of_character (T c) (fun j ↦ analyticOrderNatAt (P.φ j) 0) χ hs
    ⟨i, hpos, hχ⟩ (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, Nat.one_pos, by rwa [pow_one]⟩)

end AnalyticTransverse

/-- Use the analytic coordinate criterion directly at minimal order in the
upstream model. Empty boundary requires no transverse germ. -/
theorem wordOpen_of_analytic [IsIntegral Y.X] (M : BoundaryModel (D := D) p a U Y E)
    (h : NC Y.π E)
    (hl : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
      ∃ (c : L) (P : AnalyticTransverse M (k c)),
        analyticOrderAt (∏ i, P.φ i) 0 ≤ (r : ℕ∞) ∧ P.Labels (c := c) T Q ∧
        word (T c) (fun i ↦ analyticOrderNatAt (P.φ i) 0) ≠ 1) :
    WordOpen (D := D) p a U Y E T Q := by
  apply M.wordOpen_of_transverse h
  intro r hr
  obtain ⟨c, P, hb, hax, hn⟩ := hl r hr
  obtain ⟨d, hw⟩ := P.exists_path hb hax
  exact ⟨d, hw ▸ hn⟩

end BoundaryModel

#print axioms TransverseOrders.orders_of_product
#print axioms TransverseOrders.product_bound_of_equation
#print axioms TransverseOrders.orders_of_composition
#print axioms TransverseOrders.exists_orderDisc
#print axioms TransverseOrders.OrderDisc.homotopic_power
#print axioms TransverseOrders.eventually_homotopic_powers
#print axioms TransverseOrders.AxisAction.realize
#print axioms TransverseOrders.AxisAction.of_homotopy
#print axioms TransverseOrders.AxisAction.on_torus
#print axioms TransverseOrders.OrderDisc.meridian_class
#print axioms BoundaryModel.AnalyticTransverse.exists_path_of_orders
#print axioms BoundaryModel.AnalyticTransverse.exists_path_of_composition
#print axioms BoundaryModel.AnalyticTransverse.orderOf_dvd_order_of_composition
#print axioms BoundaryModel.AnalyticTransverse.exists_path
#print axioms BoundaryModel.AnalyticTransverse.word_ne_one_of_character
#print axioms BoundaryModel.wordOpen_of_analytic

end
end Positive
