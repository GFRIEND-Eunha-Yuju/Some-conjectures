import ConeAnalytic
import PeriodComparison
import Mathlib.RingTheory.PowerSeries.Inverse
import Q478.ConeResolution
import OAI.NumberTheory.Transcendence.Geo.An.Etale
import OAI.NumberTheory.Transcendence.Geo.Point.ACRange

/-!
# The local markings on the algebraic resolution charts of the §7 cone

Base change the two invariant blowup charts along the complex fibre of the
quotient. Their finite étale double covers supply actual local analytic sections.
We evaluate the Legendre parameters on these sections using the blowdown.
Formal lines give every slope over the vertex in the first chart. We also
transfer the obstruction and the chart lifts to the full arithmetic quotient
of polarized weight-one flags. All contraction statements are chartwise.
-/

noncomputable section

namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Twelve.LegendreProduct Q478.Twelve.LegendreProduct.Cone
open ComplexFibre
open scoped TensorProduct

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 250000

/-- The structural map of the actual geometric fibre. -/
def base : Sp D ⟶ Sp QuotientRing :=
  Sp.map (B := D) (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
    (B := QuotientRing)).toRingHom

abbrev πX := Sp.map (B := D) (algebraMap ℂ D)

variable (i : Axis)

local instance chartRing : CommRing (Resolution.Chart i) := (chart i).toCommRing
local instance invariantRingInst : CommRing (Downstairs i) := (fixed i).toCommRing

/-- Base change of the spectrum of the fixed subring of `B[I/r]`. -/
def YSpec : Scheme := Limits.pullback (resolutionMap i) base

def chartMap : YSpec i ⟶ Sp (Downstairs i) := pullback.fst (resolutionMap i) base

def contraction : YSpec i ⟶ Sp D := pullback.snd (resolutionMap i) base

/-- The corresponding base change of the sign cover. -/
def USpec : Scheme := Limits.pullback (projection i) (chartMap i)

def blowupMap : USpec i ⟶ Sp (Resolution.Chart i) := pullback.fst (projection i) (chartMap i)

def forget : USpec i ⟶ YSpec i := pullback.snd (projection i) (chartMap i)

private theorem baseChange_cover {V W S : Scheme.{0}} (f : V ⟶ S) (g : W ⟶ S)
    (hf : IsFinite f ∧ Etale f) (hs : Surjective f) :
    IsFinite (pullback.snd f g) ∧ Etale (pullback.snd f g) ∧ Surjective (pullback.snd f g) := by
  obtain ⟨h₁, h₂⟩ := hf
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem forget_finite_etale : IsFinite (forget i) ∧ Etale (forget i) ∧ Surjective (forget i) :=
  baseChange_cover _ (chartMap i) (projection_finite_etale i) (projection_surjective i)

def toCover : USpec i ⟶ Sp (Cover parameter) := blowupMap i ≫ blowdown i

theorem square : toCover i ≫ quotientProjection = forget i ≫ contraction i ≫ base := by
  have h : blowupMap i ≫ projection i = forget i ≫ chartMap i :=
    pullback.condition (f := projection i) (g := chartMap i)
  have k : chartMap i ≫ resolutionMap i = contraction i ≫ base :=
    pullback.condition (f := resolutionMap i) (g := base)
  rw [toCover, Category.assoc, ← commutative_square, ← Category.assoc, h, Category.assoc, k]

abbrev πY := contraction i ≫ πX
abbrev πU := forget i ≫ πY i
abbrev YAn := (πY i).An (Sp.pt (RingHom.id ℂ))
abbrev UAn := (πU i).An (Sp.pt (RingHom.id ℂ))

def contract : YAn i → XAn := (contraction i).an (π' := πX) rfl

def quotient : UAn i → YAn i := (forget i).an (π' := πY i) rfl

theorem hol_contract (y : YAn i) : HolAt (contract i) y :=
  (contraction i).regAt_an (π' := πX) rfl y

theorem quotient_surjective : Function.Surjective (quotient i) := by
  have : Etale (forget i) := (forget_finite_etale i).2.1
  have : Surjective (forget i) := (forget_finite_etale i).2.2
  intro y
  obtain ⟨u, hu⟩ := (forget i).ac_surjective y.val
  refine ⟨⟨u, ?_⟩, Subtype.ext hu⟩
  rw [πU, Scheme.pt.pt_comp, hu]
  exact y.property

theorem quotient_holIsoAt (u : UAn i) : HolIsoAt (quotient i) u := by
  have : Etale (forget i) := (forget_finite_etale i).2.1
  exact (forget i).holIsoAt_an (π' := πY i) rfl u

/-- Local analytic sections of the actual finite étale cover, also over the vertex. -/
theorem local_section (y : YAn i) :
    ∃ σ : YAn i → UAn i, HolAt σ y ∧ quotient i ∘ σ =ᶠ[𝓝 y] id := by
  obtain ⟨u, rfl⟩ := quotient_surjective i y
  obtain ⟨σ, hσ, -, h⟩ := (quotient_holIsoAt i u).exists_inverse
  exact ⟨σ, hσ, h⟩

/-- Evaluation on the open arithmetic cone after the blowdown of the cover. -/
def ev (u : UAn i) : Cover parameter →+* ℂ := ((toCover i).pt u.val).toRingHom

theorem hol_ev (u : UAn i) (r : Cover parameter) : HolAt (fun v => ev i v r) u :=
  ((Sp.regAt_toRingHom_apply ((toCover i).pt u.val) r).comp
    ((toCover i).regAt_pt u.val)).comp regAt_subtype_val

theorem invariant_eval (u : UAn i) (r : QuotientRing) :
    pointEquiv (contract i (quotient i u)) (1 ⊗ₜ[sixthRing] r) = ev i u r.val := by
  have h : quotientProjection.pt ((toCover i).pt u.val) =
      base.pt ((contraction i).pt ((forget i).pt u.val)) := by
    rw [← Scheme.pt.pt_comp, square, Scheme.pt.pt_comp, Scheme.pt.pt_comp]
  change (Sp.map (invariantRing parameter).val.toRingHom).pt _ = (Sp.map (B := D)
    (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
      (B := QuotientRing)).toRingHom).pt _ at h
  rw [Sp.map_pt, Sp.map_pt] at h
  exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective h.symm) r

/-- The three parameters, in the order of the factors in §7. -/
def legendre (u : UAn i) : Fin 3 → ℂ :=
  ![ev i u (coord parameter .t), ev i u (coord parameter .a) ^ 2 + 3,
    ev i u (coord parameter .b) ^ 2 + 4]

private theorem relations_at (u : UAn i) :
    equations (ev i u (algebraMap Laurent (Cover parameter) parameter))
      (fun j => ev i u (coord parameter j)) :=
  BaseChange.map_equations _ _ (coord_equations parameter) (ev i u)

theorem valid_legendre (u : UAn i) (j : Fin 3) : Valid (legendre i u j) := by
  obtain ⟨ht, -, -, hw⟩ := relations_at i u
  have hs := ((parameter_unit.map (algebraMap Laurent (Cover parameter))).map (ev i u)).ne_zero
  have hu := (isUnit_iff_exists_inv.mpr ⟨_, hw⟩).ne_zero
  have hp : Valid (ev i u (coord parameter .a) ^ 2 + 3) ∧
      Valid (ev i u (coord parameter .b) ^ 2 + 4) := by
    simpa only [Valid, denom, mul_ne_zero_iff, sub_ne_zero, and_assoc] using hu
  fin_cases j
  · have hn := ne_of_eq_of_ne ht hs
    rw [mul_ne_zero_iff, sub_ne_zero] at hn
    exact ⟨hn.1, Ne.symm hn.2⟩
  · exact hp.1
  · exact hp.2

theorem hol_legendre (u : UAn i) (j : Fin 3) : HolAt (fun v => legendre i v j) u := by
  fin_cases j
  · exact hol_ev i u (coord parameter .t)
  · exact ((hol_ev i u (coord parameter .a)).pow 2).add regAt_const
  · exact ((hol_ev i u (coord parameter .b)).pow 2).add regAt_const

theorem marked_coords (u : UAn i) : (coordEquiv (contract i (quotient i u))).val.1 =
    (legendre i u 0 * (1 - legendre i u 0), ev i u (coord parameter .a),
      ev i u (coord parameter .b)) := by
  rw [coordEquiv_val, coordinates]
  simp only [invariant_eval, Prod.mk.injEq]
  exact ⟨(relations_at i u).1.symm, rfl, rfl⟩

/-- Equality in the unordered product period quotient before any marking choices. -/
theorem marked_period (u : UAn i) :
    periodAn (contract i (quotient i u)) = productPeriod (legendre i u) := by
  change periodMap (coordEquiv (contract i (quotient i u))).val = _
  rw [periodMap, marked_coords]
  apply congrArg (coarse (n := 3))
  funext j
  fin_cases j
  · exact branchJ_param _
  · rfl
  · rfl

/-- On the inverse image of the vertex the two constant elliptic factors
survive, and at the obstruction point every marking has first parameter `1/2`. -/
theorem exceptional_parameters (u : UAn i) {z : ℂ}
    (h : (coordEquiv (contract i (quotient i u))).val = vertex z) :
    legendre i u 0 * (1 - legendre i u 0) = z ∧
    legendre i u 1 = 3 ∧ legendre i u 2 = 4 := by
  have he := (marked_coords i u).symm.trans (congrArg Prod.fst h)
  simp only [vertex, Prod.mk.injEq] at he
  exact ⟨he.1, by simp [legendre, he.2.1], by simp [legendre, he.2.2]⟩

theorem branch_parameters (u : UAn i) (h : contract i (quotient i u) = branchPoint) :
    legendre i u = ![(1/2 : ℂ), 3, 4] := by
  obtain ⟨ht, ha, hb⟩ := exceptional_parameters i u (by rw [h, branch_coords] :
    (coordEquiv (contract i (quotient i u))).val = vertex (1/4))
  have he : legendre i u 0 = 1/2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (by
    linear_combination -ht))
  funext j
  fin_cases j
  · exact he
  · exact ha
  · exact hb

/-- One local section of the double cover and three local markings. The
invariant identity holds separately for each ordered elliptic factor. -/
theorem local_marking (y : YAn i) :
    ∃ (σ : YAn i → UAn i) (l : YAn i → Domain 3), HolAt σ y ∧
      (∀ j, HolAt (fun z => (l z j : ℂ)) y) ∧
      ∀ᶠ z in 𝓝 y, quotient i (σ z) = z ∧
        (∀ j, Q478.Twelve.LegendrePeriod.modularJ (l z j) =
          Q478.Branch.legendreJ (legendre i (σ z) j)) ∧
        periodAn (contract i z) = project (l z) := by
  obtain ⟨σ, hσ, hs⟩ := local_section i y
  have ht (j : Fin 3) : HolAt (fun z => legendre i (σ z) j) y :=
    (hol_legendre i (σ y) j).comp hσ
  choose C hC using fun j => Q478.Twelve.LegendrePeriod.exists_chart
    (valid_legendre i (σ y) j).1 (valid_legendre i (σ y) j).2
  let l : YAn i → Domain 3 := fun z j => (C j).lift (legendre i (σ z) j)
  refine ⟨σ, l, hσ, fun j =>
    (holAt_of_analyticAt ((C j).analytic _ (hC j))).comp
      (f := fun z => legendre i (σ z) j) (ht j), ?_⟩
  have h : ∀ᶠ z in 𝓝 y, ∀ j, legendre i (σ z) j ∈ (C j).domain :=
    eventually_all.mpr fun j => (ht j).continuousAt.eventually ((C j).isOpen_domain.eventually_mem (hC j))
  filter_upwards [h, hs] with z hz ez
  change quotient i (σ z) = z at ez
  have e (j : Fin 3) := (C j).equation _ (hz j)
  refine ⟨ez, e, ?_⟩
  exact (congrArg (periodAn ∘ contract i) ez.symm).trans ((marked_period i (σ z)).trans
    (coarse_eq_project_iff.mpr ⟨1, fun j => (e j).symm⟩))

theorem resolved_holomorphic (y : YAn i) : HasLift (periodAn ∘ contract i) y := by
  obtain ⟨σ, l, -, hl, he⟩ := local_marking i y
  exact ⟨l, hl, he.mono fun _ h => h.2.2⟩

/-- Polarization, analytic sections of the filtration and Griffiths
transversality along every finite-dimensional holomorphic plot. -/
theorem resolved_horizontal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [Plots E] [IsHolModel E] {p : E → YAn i} {x : E} (hp : HolAt p x) :
    HorizontalLiftAt Set.univ ((periodAn ∘ contract i) ∘ p) x := by
  obtain ⟨l, hl, he⟩ := resolved_holomorphic i (p x)
  apply horizontalLiftAt_iff.mpr
  refine ⟨l ∘ p, fun j => ((hl j).comp hp).analyticAt, ?_⟩
  filter_upwards [hp.continuousAt.eventually he] with _ h _
  exact h

/-- In particular even the vertex germ cannot be lifted holomorphically
through the contraction of either algebraic chart at `s = 1/4`. -/
theorem no_vertex_section :
    ¬ ∃ f : VertexAn → YAn i, HolAt f (vertexParam (1/4)) ∧
        contract i ∘ f =ᶠ[𝓝 (vertexParam (1/4))] includeVertex := by
  rintro ⟨f, hf, he⟩
  obtain ⟨l, hl, hp⟩ := resolved_holomorphic i (f (vertexParam (1/4)))
  refine no_vertex_lift ⟨l ∘ f, fun j => (hl j).comp hf, ?_⟩
  filter_upwards [he, hf.continuousAt.eventually hp] with z h e
  exact (congrArg periodAn h.symm).trans e

/-! ## Coverage and honest exceptional points of the invariant charts -/

/-- The affine blowup chart has the expected mapping property over a domain.
A nonzero radial parameter need not be a unit. The given ratios ensure the
fraction-field evaluation actually takes values in the domain. -/
theorem lift_ratios {R : Type} [CommRing R] [IsDomain R]
    (f : Cover parameter →+* R) (hf : f (axis i).val ≠ 0) (v : Ray → R)
    (hv : ∀ j, f (component j) = f (axis i).val * v j) :
    ∃ g : Resolution.Chart i →+* R, (∀ r, g (Resolution.pullback i r) = f r) ∧
      ∀ j, g (direction i j) = v j := by
  let K := FractionRing R
  let e := algebraMap R K
  have hi : Function.Injective e := IsFractionRing.injective R K
  have hn : e (f (axis i).val) ≠ 0 := (map_ne_zero_iff e hi).mpr hf
  let l : Ambient i →+* K := IsLocalization.Away.lift (axis i).val (g := e.comp f)
    (isUnit_iff_ne_zero.mpr hn)
  let m := l.comp (chart i).val.toRingHom
  have hl (r : Cover parameter) : l (algebraMap _ (Ambient i) r) = e (f r) :=
    IsLocalization.Away.lift_eq (axis i).val (g := e.comp f) _ r
  have hm (r : Cover parameter) : m (Resolution.pullback i r) = e (f r) := hl r
  have hj (j : Ray) : m (direction i j) = e (v j) := by
    apply mul_left_cancel₀ hn
    rw [← hm, ← map_mul, radial_direction, hm, hm, hv, map_mul]
  have hr (x : Resolution.Chart i) : ∃ r, e r = m x := by
    rcases x with ⟨x, hx⟩
    change ∃ r, e r = l x
    change x ∈ Algebra.adjoin (Cover parameter) (Set.range (fraction i)) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨j, rfl⟩ := h
      exact ⟨v j, (hj j).symm⟩
    | algebraMap x => exact ⟨f x, (hl x).symm⟩
    | add _ _ _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
    | mul _ _ _ _ ha hb =>
      obtain ⟨a, ha⟩ := ha
      obtain ⟨b, hb⟩ := hb
      exact ⟨a*b, by rw [map_mul, ha, hb, map_mul]⟩
  choose g hg using hr
  refine ⟨{ toFun := g
            map_zero' := hi (by rw [hg, map_zero, map_zero])
            map_one' := hi (by rw [hg, map_one, map_one])
            map_add' := fun x y => hi (by rw [hg, map_add, map_add, hg, hg])
            map_mul' := fun x y => hi (by rw [hg, map_mul, map_mul, hg, hg]) }, ?_, ?_⟩
  · exact fun r => hi ((hg _).trans (hm r))
  · exact fun j => hi ((hg _).trans (hj j))

private theorem realize (x : XAn) (f : Resolution.Chart i →+* ℂ)
    (h : quotientProjection.pt ((blowdown i).pt (Sp.pt f)) = base.pt x.val) :
    ∃ y : YAn i, contract i y = x ∧ (chartMap i).pt y.val = (projection i).pt (Sp.pt f) := by
  let p := (projection i).pt (Sp.pt f)
  have e : (resolutionMap i).pt p = base.pt x.val := by
    rw [show p = (projection i).pt (Sp.pt f) from rfl, ← Scheme.pt.pt_comp,
      commutative_square, Scheme.pt.pt_comp, h]
  let y : (YSpec i).pt ℂ := ⟨pullback.lift p.hom x.val.hom (f := resolutionMap i)
    (g := base) (congrArg Scheme.pt.hom e)⟩
  have hy : (contraction i).pt y = x.val := Scheme.pt.ext (pullback.lift_snd _ _ _)
  refine ⟨⟨y, ?_⟩, Subtype.ext hy, Scheme.pt.ext (pullback.lift_fst _ _ _)⟩
  rw [πY, Scheme.pt.pt_comp, hy]
  exact x.property

private theorem cover_lift (x : XAn) :
    ∃ g : Cover parameter →+* ℂ, quotientProjection.pt (Sp.pt g) = base.pt x.val := by
  have : IsFinite quotientProjection := quotientProjection_finite
  have : Surjective quotientProjection := quotientProjection_surjective
  obtain ⟨p, hp⟩ := quotientProjection.ac_surjective (base.pt x.val)
  exact ⟨p.toRingHom, by rw [Sp.pt_toRingHom, hp]⟩

private theorem realize_above (x : XAn) (g : Cover parameter →+* ℂ)
    (hg : quotientProjection.pt (Sp.pt g) = base.pt x.val)
    (f : Resolution.Chart i →+* ℂ) (hf : ∀ r, f (Resolution.pullback i r) = g r) :
    ∃ y : YAn i, contract i y = x ∧ (chartMap i).pt y.val = (projection i).pt (Sp.pt f) := by
  refine realize i x f ?_
  change quotientProjection.pt ((Sp.map (Resolution.pullback i)).pt (Sp.pt f)) = _
  rw [Sp.map_pt, Sp.toRingHom_pt, show f.comp (Resolution.pullback i) = g from RingHom.ext hf, hg]

/-- The fixed projective ratio `b/a` on the first invariant chart. -/
def slopeCoord : Downstairs .a := ⟨direction .a .b, Subtype.ext (localizedAction_fraction .a .b)⟩

def slope (y : YAn .a) : ℂ := ((chartMap .a).pt y.val).toRingHom slopeCoord

/-- Lift the formal line `(a,b,c,d) = X(1,b₀,c₀,d₀)` through the vertex
and take its closed point in the blowup chart. The two remaining Legendre
parameters at the closed point make the denominator a unit in `ℂ⟦X⟧`. -/
private theorem lift_vertex (g : Cover parameter →+* ℂ)
    (ha : g (coord parameter .a) = 0) (hb : g (coord parameter .b) = 0) (b : ℂ) :
    ∃ f : Resolution.Chart .a →+* ℂ,
      (∀ r, f (Resolution.pullback .a r) = g r) ∧ f (direction .a .b) = b := by
  obtain ⟨ht, hc, hd, hw⟩ := BaseChange.map_equations _ _ (coord_equations parameter) g
  dsimp only at ht hc hd hw
  rw [ha, hb] at hc hd hw
  have hcz : g (coord parameter .c) = 0 := sq_eq_zero_iff.mp (by simpa using hc)
  have hdz : g (coord parameter .d) = 0 := sq_eq_zero_iff.mp (by simpa using hd)
  obtain ⟨c, hc'⟩ := IsAlgClosed.exists_pow_nat_eq (1 + b^2) (by decide : 0 < 2)
  obtain ⟨d, hd'⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 2*b^2) (by decide : 0 < 2)
  let C : ℂ →+* PowerSeries ℂ := PowerSeries.C
  let X : PowerSeries ℂ := PowerSeries.X
  let E : PowerSeries ℂ →+* ℂ := PowerSeries.constantCoeff
  have hX : E X = 0 := PowerSeries.constantCoeff_X
  have hC (z) : E (C z) = z := PowerSeries.constantCoeff_C z
  have hu : IsUnit (denom X (X * C b)) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (E (denom X (X * C b)))
    simpa only [denom, map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, hX, zero_mul]
      using isUnit_iff_exists_inv.mpr ⟨_, hw⟩
  obtain ⟨w, hw'⟩ := isUnit_iff_exists_inv.mp hu
  let k := C.comp (g.comp (algebraMap Laurent (Cover parameter)))
  let q : Coord → PowerSeries ℂ
    | .t => C (g (coord parameter .t))
    | .a => X
    | .b => X * C b
    | .c => X * C c
    | .d => X * C d
    | .w => w
  have hq : equations (k parameter) q := by
    refine ⟨?_, ?_, ?_, hw'⟩
    · simpa only [k, q, RingHom.comp_apply, map_mul, map_sub, map_one] using congrArg C ht
    · dsimp only [q]
      rw [mul_pow, ← map_pow, hc', map_add, map_one, map_pow]
      ring
    · dsimp only [q]
      rw [mul_pow, ← map_pow, hd', map_add, map_one, map_mul, map_ofNat, map_pow]
      ring
  let v : Ray → PowerSeries ℂ
    | .a => 1
    | .b => C b
    | .c => C c
    | .d => C d
  let k' := BaseChange.eval parameter k q hq
  have haxis : k' (axis .a).val = X := BaseChange.eval_coord parameter k q hq .a
  have hv (j : Ray) : k' (component j) = k' (axis .a).val * v j := by
    rw [haxis]
    cases j <;> simp only [k', component, BaseChange.eval_coord, q, v, mul_one]
  obtain ⟨f, hf, hdir⟩ := lift_ratios .a k' (ne_of_eq_of_ne haxis PowerSeries.X_ne_zero) v hv
  have he : E.comp k' = g := by
    apply BaseChange.hom_ext parameter
    · intro r
      rw [RingHom.comp_apply, show k' (algebraMap Laurent (Cover parameter) r) = k r from
        BaseChange.eval_scalar _ _ _ _ _, show k r = C (g (algebraMap _ _ r)) from rfl, hC]
    · intro j
      rw [RingHom.comp_apply, show k' (coord parameter j) = q j from BaseChange.eval_coord _ _ _ _ _]
      cases j <;> simp only [q, hC, hX, map_mul, zero_mul, ha, hb, hcz, hdz]
      apply left_inv_eq_right_inv _ hw
      rw [mul_comm]
      have hew := congrArg E hw'
      simpa only [denom, map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, hX, zero_mul] using hew
  refine ⟨E.comp f, fun r => ?_, ?_⟩
  · rw [RingHom.comp_apply, hf]
    exact DFunLike.congr_fun he r
  · rw [RingHom.comp_apply, hdir]
    exact hC b

private theorem cover_eval {x : XAn} {g : Cover parameter →+* ℂ}
    (hg : quotientProjection.pt (Sp.pt g) = base.pt x.val) (r : QuotientRing) :
    pointEquiv x (1 ⊗ₜ[sixthRing] r) = g r.val := by
  change (Sp.map (invariantRing parameter).val.toRingHom).pt (Sp.pt g) = (Sp.map (B := D)
    (Algebra.TensorProduct.includeRight (R := sixthRing) (A := ℂ)
      (B := QuotientRing)).toRingHom).pt _ at hg
  rw [Sp.map_pt, Sp.toRingHom_pt, Sp.map_pt] at hg
  exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective hg.symm) r

/-- Every value of the invariant direction `b/a` occurs over each vertex point. -/
theorem slope_surjective (x : XAn) (hx : (coordEquiv x).val.1.2 = (0,0)) (b : ℂ) :
    ∃ y : YAn .a, contract .a y = x ∧ slope y = b := by
  obtain ⟨g, hg⟩ := cover_lift x
  rw [coordEquiv_val, coordinates] at hx
  simp only [cover_eval hg, Prod.mk.injEq] at hx
  obtain ⟨f, hf, hb⟩ := lift_vertex g hx.1 hx.2 b
  obtain ⟨y, hy, he⟩ := realize_above .a x g hg f hf
  refine ⟨y, hy, ?_⟩
  unfold slope
  rw [he]
  change ((Sp.map (fixed .a).val.toRingHom).pt (Sp.pt f)).toRingHom slopeCoord = _
  rw [Sp.map_pt, Sp.toRingHom_pt, Sp.toRingHom_pt]
  exact hb

theorem uncountable_exceptional (x : XAn) (hx : (coordEquiv x).val.1.2 = (0,0)) :
    ¬ {y : YAn .a | contract .a y = x}.Countable := by
  intro h
  apply Set.not_countable_univ (α := ℝ)
  refine (h.image (fun y => (slope y).re)).mono ?_
  intro b _
  obtain ⟨y, hy, he⟩ := slope_surjective x hx b
  exact ⟨y, hy, congrArg Complex.re he⟩

theorem infinite_exceptional (x : XAn) (hx : (coordEquiv x).val.1.2 = (0,0)) :
    {y : YAn .a | contract .a y = x}.Infinite := by
  exact fun h => uncountable_exceptional x hx h.countable

theorem infinite_branch_period :
    {y : YAn .a | periodAn (contract .a y) = periodAn branchPoint}.Infinite := by
  refine (infinite_exceptional branchPoint (by rw [branch_coords]; rfl)).mono ?_
  exact fun y hy => congrArg periodAn hy

/-- A point with nonzero radial coordinate lifts by ordinary localization. -/
theorem lift_off_axis (x : XAn) (h : pointEquiv x (1 ⊗ₜ[sixthRing] axis i) ≠ 0) :
    ∃ y : YAn i, contract i y = x := by
  obtain ⟨g, hg⟩ := cover_lift x
  rw [cover_eval hg] at h
  let f : Ambient i →+* ℂ := IsLocalization.Away.lift (axis i).val (g := g)
    (isUnit_iff_ne_zero.mpr h)
  obtain ⟨y, hy, -⟩ := realize_above i x g hg (f.comp (chart i).val.toRingHom)
    (fun r => IsLocalization.Away.lift_eq (axis i).val (g := g) (isUnit_iff_ne_zero.mpr h) r)
  exact ⟨y, hy⟩

/-- The two algebraic chart contractions jointly cover the actual complex fibre. -/
theorem charts_cover (x : XAn) : ∃ j, ∃ y : YAn j, contract j y = x := by
  by_cases ha : pointEquiv x (1 ⊗ₜ[sixthRing] axis .a) = 0
  · by_cases hb : pointEquiv x (1 ⊗ₜ[sixthRing] axis .b) = 0
    · obtain ⟨y, hy, -⟩ := slope_surjective x (Prod.ext ha hb) 0
      exact ⟨.a, y, hy⟩
    · exact ⟨.b, lift_off_axis .b x hb⟩
  · exact ⟨.a, lift_off_axis .a x ha⟩

/-- The analytic assertions of §7 on the original affine quotient and on
its two algebraic resolution charts. A single resolved chart already has
an infinite period fibre, although the original map has finite fibres. -/
theorem cone_resolution_period :
    Continuous periodAn ∧
    (∀ q, {x : XAn | periodAn x = q}.Finite) ∧
    ¬ HasLift periodAn branchPoint ∧
    (∀ x, ∃ j, ∃ y : YAn j, contract j y = x) ∧
    (∀ j, ∀ y : YAn j, HasLift (periodAn ∘ contract j) y) ∧
    (∀ j (p : ℂ → YAn j) x, HolAt p x →
      HorizontalLiftAt Set.univ ((periodAn ∘ contract j) ∘ p) x) ∧
    {y : YAn .a | periodAn (contract .a y) = periodAn branchPoint}.Infinite :=
  ⟨continuous_periodAn, finite_periodAn, no_branch_lift, charts_cover, resolved_holomorphic,
    fun j _ _ hp => resolved_horizontal j hp, infinite_branch_period⟩

/-! ## The full polarized period quotient on the actual analytic spaces -/

open PolarizedOrbit (PeriodDomain PeriodTarget matrix diagonal FlagLiftAt)

/-- No other point is an obstruction, even for the product marking. -/
theorem lift_iff (x : XAn) : HasLift periodAn x ↔ x ≠ branchPoint := by
  refine ⟨fun h e => no_branch_lift (e ▸ h), fun hx => ?_⟩
  have hn : (coordEquiv x).val ≠ vertex (1/4) := fun h => hx
    (coordEquiv.injective (Subtype.ext (h.trans branch_coords.symm)))
  obtain ⟨l, hl, he⟩ := horizontalLiftAt_iff.mp
    ((Q478.Twelve.LegendreProduct.Cone.horizontal_iff (coordEquiv x).property).mpr hn)
  refine ⟨fun z => l (coordEquiv z).val, fun j =>
    (holAt_of_analyticAt (hl j)).comp (f := fun z : XAn => (coordEquiv z).val)
      (hol_coordEquiv x).subtype_val, ?_⟩
  filter_upwards [(hol_coordEquiv x).subtype_val.continuousAt.eventually he] with z hz
  exact hz (coordEquiv z).property

def polarized : XAn → PeriodTarget 3 := PolarizedOrbit.compare 3 ∘ periodAn

/-- Local lifts to arbitrary polarized flags. Holomorphy is tested on the
entries of the normalized Siegel matrix on the analytic space itself. -/
def HasFlagLift {T : Type} [TopologicalSpace T] [Plots T] (f : T → PeriodTarget 3) (x : T) : Prop :=
  ∃ F : T → PeriodDomain 3, (∀ j k, HolAt (fun y => matrix (F y) j k) x) ∧
    ∀ᶠ y in 𝓝 x, f y = PolarizedOrbit.quotient (F y)

theorem flag_of_product {T : Type} [TopologicalSpace T] [Plots T] {f : T → Target 3} {x : T}
    (h : HasLift f x) : HasFlagLift (PolarizedOrbit.compare 3 ∘ f) x := by
  obtain ⟨l, hl, he⟩ := h
  refine ⟨diagonal ∘ l, ?_, he.mono fun _ hy => congrArg (PolarizedOrbit.compare 3) hy⟩
  intro j k
  by_cases hj : j = k
  · simpa only [Function.comp_apply, PolarizedOrbit.matrix_diagonal, ite_eq_left hj] using hl j
  · simp only [Function.comp_apply, PolarizedOrbit.matrix_diagonal, ite_eq_right hj]
    exact regAt_const

/-- The restriction along a holomorphic disc gives analytic sections of the
filtration. The open-disc comparison allows a change by any integral symplectic
matrix, so the obstruction does not depend on a chosen product decomposition. -/
theorem no_polarized_branch_lift : ¬ HasFlagLift polarized branchPoint := by
  rintro ⟨F, hf, he⟩
  let p := includeVertex ∘ vertexParam
  have hp : HolAt p (1/4) := (hol_includeVertex _).comp (hol_vertexParam (by norm_num))
  have h : FlagLiftAt Set.univ (PolarizedOrbit.compare 3 ∘ (periodAn ∘ p)) (1/4) := by
    refine ⟨F ∘ p, PolarizedOrbit.MatrixAnalyticAt.sections ?_, ?_⟩
    · exact fun j k => ((hf j k).comp (f := p) hp).analyticAt
    · filter_upwards [hp.continuousAt.eventually he] with z hz _
      exact hz
  apply no_disc_lift (f := periodAn ∘ p) 0 _
    ((PolarizedOrbit.flagLift_iff_of_mem_nhds Filter.univ_mem).mp h)
  filter_upwards [continuousAt_id.eventually_ne (show (1/4 : ℂ) ≠ 0 by norm_num)] with z hz
  change ∃ _, periodAn (includeVertex (vertexParam z)) = _ ∧ _
  rw [period_vertex, vertexParam_s (show z ≠ 0 from hz)]
  exact ⟨_, rfl, rfl⟩

theorem polarized_lift_iff (x : XAn) : HasFlagLift polarized x ↔ x ≠ branchPoint :=
  ⟨fun h e => no_polarized_branch_lift (e ▸ h), fun hx => flag_of_product ((lift_iff x).mpr hx)⟩

theorem resolved_polarized (y : YAn i) : HasFlagLift (polarized ∘ contract i) y :=
  flag_of_product (resolved_holomorphic i y)

/-- The same polarized lift works for every plot through `y`. Each pullback
has analytic sections and satisfies Griffiths transversality near its centre. -/
theorem resolved_polarized_horizontal (y : YAn i) :
    ∃ F : YAn i → PeriodDomain 3,
      (∀ᶠ z in 𝓝 y, polarized (contract i z) = PolarizedOrbit.quotient (F z)) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
        [FiniteDimensional ℂ E] [Plots E] [IsHolModel E] (p : E → YAn i) (x : E),
        p x = y → HolAt p x → ∀ᶠ t in 𝓝 x, PolarizedOrbit.SectionsAt (F ∘ p) t ∧
          Q478.Hodge.HodgeGrading.HorizontalAt (fun w => (F (p w)).val) t ∧
          polarized (contract i (p t)) = PolarizedOrbit.quotient (F (p t)) := by
  obtain ⟨F, hf, he⟩ := resolved_polarized i y
  refine ⟨F, he, ?_⟩
  intro E _ _ _ _ _ _ p x e hp
  subst y
  have hm : PolarizedOrbit.MatrixAnalyticAt (F ∘ p) x :=
    fun j k => ((hf j k).comp (f := p) hp).analyticAt
  have ha : ∀ᶠ t in 𝓝 x, PolarizedOrbit.MatrixAnalyticAt (F ∘ p) t :=
    eventually_all.mpr fun j => eventually_all.mpr fun k => (hm j k).eventually_analyticAt
  filter_upwards [ha, hp.continuousAt.eventually he] with t ht ht'
  exact ⟨ht.sections, PolarizedOrbit.horizontal (F ∘ p) t, ht'⟩

theorem polarized_finite (q : PeriodTarget 3) : {x : XAn | polarized x = q}.Finite := by
  by_cases h : q ∈ Set.range (PolarizedOrbit.compare 3)
  · obtain ⟨r, rfl⟩ := h
    simpa only [polarized, Function.comp_apply, (PolarizedOrbit.compare 3).injective.eq_iff]
      using finite_periodAn r
  exact Set.finite_empty.subset fun x hx => (h ⟨periodAn x, hx⟩).elim

theorem polarized_uncountable (x : XAn) (hx : (coordEquiv x).val.1.2 = (0,0)) :
    ¬ {y : YAn .a | polarized (contract .a y) = polarized x}.Countable := by
  intro h
  exact uncountable_exceptional x hx (h.mono fun y hy => congrArg polarized hy)

/-- The chartwise form of the threefold period assertions for the full
arithmetic weight-one quotient. The obstruction is precisely the single
branch point, whereas every resolved point admits a lift. -/
theorem cone_resolution_polarized :
    Continuous polarized ∧
    (∀ q, {x : XAn | polarized x = q}.Finite) ∧
    (∀ x, HasFlagLift polarized x ↔ x ≠ branchPoint) ∧
    (∀ x, ∃ j, ∃ y : YAn j, contract j y = x) ∧
    (∀ j, ∀ y : YAn j, HasFlagLift (polarized ∘ contract j) y) ∧
    ¬ {y : YAn .a | polarized (contract .a y) = polarized branchPoint}.Countable :=
  ⟨(PolarizedOrbit.continuous_compare 3).comp continuous_periodAn, polarized_finite,
    polarized_lift_iff, charts_cover, resolved_polarized,
    polarized_uncountable branchPoint (by rw [branch_coords]; rfl)⟩

end Q478.Cone.QuotientModel.Resolution.ComplexCharts

end
