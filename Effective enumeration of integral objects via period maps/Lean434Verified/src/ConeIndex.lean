import ConeGlue
import ConeSmooth
import OAI.NumberTheory.Transcendence.Geo.Smooth.Closed
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# The squared residue and its exceptional coefficient on the §7 quotient

Retain the normalization `(ds ∧ da ∧ db)² / Δ` on both sides of the contraction.
The radius is a smooth coordinate even over the ramified time. This controls
multiplicities of the scheme-theoretic exceptional divisor.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors TensorProduct

set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000

open private lift_chart time radius upScalars downScalars upper_square chart_directions
  base_ext formal_coordinates from ConeSmooth

namespace Index

abbrev Y := Glue.Resolved
abbrev f := Glue.blowdown
abbrev F := Glue.exc f
abbrev π := f ≫ πX

theorem smooth : SmoothN π 3 := Glue.smooth_glued smoothN_πY

theorem log_square : ((canonical π * cartierLine F)^2).Isomorphic 1 :=
  Glue.global_log_bicanonical_trivial smoothN_πY

theorem log_frame : ∃ w : Y.Rawˣ, ((canonical π * cartierLine F)^2).Reg w.val ∧
    Glue.disc f * w.val = (Glue.vol f smooth * cartierSection F)^2 :=
  Glue.global_log_bicanonical_frame smoothN_πY

section Radius
variable (i : Axis)
local instance idxChartRing : CommRing (Chart i) := (chart i).toCommRing
local instance idxFixedRing : CommRing (Downstairs i) := (fixed i).toCommRing

/-- Lift the radius independently, keeping a lift of all three directions.
This uses the actual presentation of the blowup subring from `ConeSmooth`. -/
private lemma formal_radius {A : Type} [CommRing A] [IsLocalRing A]
    (g : Chart i →+* A) (hg : g.FormallyEtale) :
    (g.comp (upScalars i)).FormalCoord (fun _ : Unit => g (radius i)) := by
  obtain ⟨_,hz⟩ := formal_coordinates i g hg
  apply RingHom.FormalCoord.of_lift
  intro B inst p surj hp r hr v hv
  have := RingHom.isLocalRing_of_thickening p surj ⟨2,hp⟩
  have := IsLocalHom.of_surjective p surj
  obtain ⟨a,ha,-⟩ := hz.formalCoord.formallySmooth.lift surj ⟨2,hp⟩
    (r := r) (a := RingHom.id A) hr
  let l := a.comp g
  have el (x) : p (l x) = g x := RingHom.congr_fun ha (g x)
  obtain ⟨-,-,ec,ed,-⟩ := chart_directions i l
  obtain ⟨G,hG,-,hs,-⟩ := lift_chart i g p r (l (time i)) (v ())
    (l (direction i (slopeRay i))) (l (direction i .c)) (l (direction i .d))
    (el _) (hv ()) (el _) (el _) (el _) ec ed
  obtain ⟨b,hb,he⟩ := hg.formallySmooth.lift surj ⟨2,hp⟩ (r := G) (a := RingHom.id A) hG
  exact ⟨b,hb,base_ext _ _,fun _ => (RingHom.congr_fun he (radius i)).trans hs⟩

private lemma radius_coord (x : Sp (Chart i)) :
    (projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing)).Coord x
      (fun _ : Unit => Sp.raw (radius i) x) := by
  have he : Sp.map (upScalars i) =
      projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing) := by
    rw [upScalars, downScalars, Sp.map_comp, Sp.map_comp]
    rfl
  have := (smoothN_arithmetic_cover i).smooth
  refine Sp.coord_iff.mpr ⟨Scheme.Hom.fpAt .., ?_⟩
  rw [← he, Sp.map_pt, Sp.toRingHom_pt]
  exact formal_radius i _ (Sp.formallyEtale_ptOs x)

private def bridge : USpec i ⟶ Y := forget i ≫ Glue.attachChart i

private lemma bridge_comp : bridge i ≫ π = πU i := by
  rw [bridge, π, f, Category.assoc, ← Category.assoc (Glue.attachChart i), Glue.attach_comm]

private lemma bridge_center : F.comap (bridge i) =
    ((exceptional i).comap (projection i)).comap (blowupMap i) := by
  have e : blowupMap i ≫ projection i = forget i ≫ chartMap i :=
    CategoryTheory.Limits.pullback.condition
  rw [bridge, comap_comp, F, f, Glue.exc_pull _ (Glue.attach_comm i), Glue.exc_chart,
    E, ← comap_comp, ← comap_comp, e]

private lemma upper_generator (x : USpec i) :
    ∃ t : Unit → (USpec i).Os x, (bridge i ≫ π).Coord x t ∧
      (F.comap (bridge i)).stalk x = Ideal.span (Set.range t) := by
  have hc := Scheme.Hom.Coord.baseChange (upper_square i) (x' := x)
    (radius_coord i (blowupMap i x))
  rw [bridge_comp, bridge_center]
  refine ⟨_,hc,?_⟩
  rw [stalk_comap, stalk_comap, (cuts_exceptional i).stalk, Ideal.map_span,
    Set.image_singleton, Ideal.map_span, Set.image_singleton, Function.comp_def, Set.range_const]
  have e : (projection i).rawMap (Sp.raw (resolve i (axis i))) = Sp.raw (radius i) := by
    change (Sp.map (algebraMap (Downstairs i) (Chart i))).rawMap _ = _
    change _ = Sp.raw (algebraMap (Downstairs i) (Chart i) (resolve i (axis i)))
    simpa [Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 (Sp (Chart i)))
      (algebraMap (Downstairs i) (Chart i)) (resolve i (axis i))
  rw [← Scheme.Hom.rawMap_apply, e]

end Radius

/-- The actual exceptional ideal is cut out by one smooth parameter on the
whole glued scheme, using the étale charts to detect coordinates. -/
theorem exceptional_coord (z : Y) (hz : z ∈ F.support) :
    π.Coord z (fun _ : Unit => cartierSection F z) := by
  have := smooth.smooth
  obtain ⟨i,y,rfl⟩ := Glue.chart_cover z
  obtain ⟨x,rfl⟩ := (forget_finite_etale i).2.2.1 y
  change bridge i x ∈ F.support at hz
  change π.Coord (bridge i x) (fun _ : Unit => cartierSection F (bridge i x))
  apply Scheme.Hom.Coord.of_precomp (i := bridge i) (z := x) _ (π.smoothAt _)
  obtain ⟨t,hc,he⟩ := upper_generator i x
  refine hc.of_same_span ?_ ?_ le_rfl
  · rw [← he, ← mem_support_iff_stalk_ne_top, support_comap]
    exact hz
  · rw [← he, stalk_comap, (cuts_cartier Glue.exceptional_cartier).stalk, Ideal.map_span,
      Set.image_singleton, Set.range_comp, Set.range_const, Set.image_singleton]

theorem exceptional_smoothIdeal : π.SmoothIdeal F where
  fg := Glue.exceptional_cartier.fg
  coord z hz := (exceptional_coord z hz).smoothIdeal_coord (by
    rw [Set.range_const, (cuts_cartier Glue.exceptional_cartier).stalk])

theorem exceptional_smooth : Smooth (F.subschemeι ≫ π) :=
  (Scheme.Hom.smoothIdeal_iff.mp exceptional_smoothIdeal).1

theorem exceptional_reduced : IsReduced F.subscheme := by
  have := exceptional_smooth
  exact Smooth.isReduced (F.subschemeι ≫ π)

section Order

local instance locally_noetherian : IsLocallyNoetherian Y := by
  have := smooth.smooth
  exact LocallyOfFiniteType.isLocallyNoetherian π

theorem exceptional_multiplicity {z : Y} (hz : Order.coheight z = 1)
    (he : z ∈ F.support) : F.colength z = 1 := by
  have := exceptional_reduced
  exact colength_eq_one ((Glue.exceptional_cartier.maximal_iff he).mpr hz)

theorem disc_finite {z : Y} (hz : Order.coheight z = 1) :
    Ring.ord (Y.Os z) (Glue.disc f z) < ⊤ := by
  have h : (Glue.branchDiv f).colength z < ⊤ :=
    (Glue.discriminant_cartier smoothN_πY).colength_lt_top hz
  rwa [colength, (Glue.cuts_disc f).stalk] at h

/-- The numerator and the denominator of the normalized square are both
measured in the local ring, including where the discriminant vanishes. -/
theorem order_balance (z : Y) :
    Ring.ord (Y.Os z) (Glue.disc f z) =
    Ring.ord (Y.Os z) (Glue.vol f smooth z ^ 2) + 2 * F.colength z := by
  obtain ⟨w, -, hw⟩ := log_frame
  have e : Glue.disc f z * w.val z = Glue.vol f smooth z ^ 2 * cartierSection F z ^ 2 := by
    simpa only [Pi.mul_apply, Pi.pow_apply, mul_pow] using congrFun hw z
  have hc : cartierSection F z ∈ (Y.Os z)⁰ :=
    (cuts_cartier Glue.exceptional_cartier).regular Glue.exceptional_cartier z
  have he : Ring.ord (Y.Os z) (cartierSection F z) = F.colength z := by
    rw [colength, (cuts_cartier Glue.exceptional_cartier).stalk]; rfl
  rw [← Ring.ord_mul_of_isUnit_right (Pi.isUnit_iff.mp w.isUnit z) (Glue.disc f z), e,
    Ring.ord_mul _ (pow_mem hc 2), Ring.ord_pow hc, he, two_smul, two_mul]

/-- At each prime divisor the coefficient of the normalized rational square
is twice the coefficient for the canonical divisor. The denominator has finite
order here, so neither natural-number conversion truncates an infinite length. -/
theorem normalized_coefficient {z : Y} (hz : Order.coheight z = 1) :
    ((Ring.ord (Y.Os z) (Glue.vol f smooth z ^ 2)).toNat -
      ((Ring.ord (Y.Os z) (Glue.disc f z)).toNat : ℚ)) / 2 =
      -((F.colength z).toNat : ℚ) := by
  have hv : Ring.ord (Y.Os z) (Glue.vol f smooth z ^ 2) < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans (order_balance z).symm.le) (disc_finite hz)
  have he : F.colength z < ⊤ := Glue.exceptional_cartier.colength_lt_top hz
  rw [order_balance z, two_mul, ENat.toNat_add hv.ne (by simp [he.ne]),
    ENat.toNat_add he.ne he.ne, Nat.cast_add, Nat.cast_add]
  ring

theorem discrepancy_minus_one {z : Y} (hz : Order.coheight z = 1) (he : z ∈ F.support) :
    ((Ring.ord (Y.Os z) (Glue.vol f smooth z ^ 2)).toNat -
      ((Ring.ord (Y.Os z) (Glue.disc f z)).toNat : ℚ)) / 2 = -1 := by
  rw [normalized_coefficient hz, exceptional_multiplicity hz he]; simp

theorem discrepancy_zero {z : Y} (hz : Order.coheight z = 1) (he : z ∉ F.support) :
    ((Ring.ord (Y.Os z) (Glue.vol f smooth z ^ 2)).toNat -
      ((Ring.ord (Y.Os z) (Glue.disc f z)).toNat : ℚ)) / 2 = 0 := by
  rw [normalized_coefficient hz, colength_eq_zero.mpr he]; simp

/-- A genuine prime divisor of coefficient `-1` specializes to a point over
`s=1/4` on the vertex. Thus the exceptional formula is non-vacuous. -/
theorem exceptional_prime : ∃ z : Y, Order.coheight z = 1 ∧ z ∈ F.support ∧
    ∃ y : YAn .a, contract .a y = branchPoint ∧ Glue.attachChart .a y.val.support ≤ z := by
  obtain ⟨y,hy,-⟩ := slope_surjective branchPoint (by rw [branch_coords]; rfl) 0
  have he : Glue.attachChart .a y.val.support ∈ F.support := by
    rw [F, Glue.exc, support_comap]
    change (f ≫ base) (Glue.attachChart .a y.val.support) ∈ (Sp.ideal center).support
    rw [← Scheme.Hom.comp_apply, ← Category.assoc, f, Glue.attach_comm,
      Scheme.Hom.comp_apply, ← Scheme.pt.support_pt]
    change base (contract .a y).val.support ∈ (Sp.ideal center).support
    rw [hy, ← Scheme.pt.support_pt, Sp.mem_support_ideal, Sp.support_asIdeal_field]
    intro r hr
    rw [RingHom.mem_ker, base, Sp.map_pt, Sp.toRingHom_pt]
    change pointEquiv (includeVertex (vertexParam (1/4))) (1 ⊗ₜ[sixthRing] r) = 0
    rw [includeVertex_eval, fibreVertexMap_tmul, RingHom.mem_ker.mp hr, TensorProduct.tmul_zero,
      map_zero, map_zero]
  obtain ⟨z,hyz,hz⟩ := exists_maximal_ge he
  exact ⟨z, Glue.exceptional_cartier.coheight hz, hz.1, y, hy, hyz⟩

end Order

/-! ## The punctured original quotient -/

open CategoryTheory.Limits

def vertexIdealX := (Sp.ideal center).comap base

def punctured : (Sp D).Opens :=
  ⟨(vertexIdealX.support : Set (Sp D))ᶜ, vertexIdealX.support.isClosed.isOpen_compl⟩

abbrev U : Scheme := punctured.toScheme
abbrev j : U ⟶ Sp D := punctured.ι

theorem mem_punctured (x : Sp D) : x ∈ punctured ↔
    ∃ i, base x ∈ PrimeSpectrum.basicOpen (axis i) := by
  change x ∉ vertexIdealX.support ↔ _
  rw [vertexIdealX, support_comap]
  change base x ∉ (Sp.ideal center).support ↔ _
  rw [Sp.mem_support_ideal]
  exact off_center_iff (base x)

section Principal

variable (i : Axis)
local instance idxChartRing' : CommRing (Chart i) := (chart i).toCommRing
local instance idxFixedRing' : CommRing (Downstairs i) := (fixed i).toCommRing

private lemma away_open {R : Type} [CommRing R] (a : R) :
    IsOpenImmersion (Sp.map (algebraMap R (Localization.Away a))) := by
  change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away a))))
  infer_instance

private lemma equiv_iso {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsIso (Sp.map e.toRingHom) :=
  ⟨⟨Sp.map e.symm.toRingHom, by
    rw [← Sp.map_comp, show e.toRingHom.comp e.symm.toRingHom =
      RingHom.id _ from RingHom.ext e.apply_symm_apply, Sp.map_id], by
    rw [← Sp.map_comp, show e.symm.toRingHom.comp e.toRingHom =
      RingHom.id _ from RingHom.ext e.symm_apply_apply, Sp.map_id]⟩⟩

private def principal : Sp (Localization.Away (axis i)) ⟶ Sp QuotientRing :=
  Sp.map (algebraMap QuotientRing (Localization.Away (axis i)))

private instance principal_open : IsOpenImmersion (principal i) := away_open (axis i)

private def inverseArm : Sp (Localization.Away (axis i)) ⟶ Sp (Downstairs i) :=
  Sp.map (resolveAway i).symm.toRingHom ≫
    Sp.map (algebraMap (Downstairs i) (Localization.Away (resolve i (axis i))))

private lemma inverseArm_open : IsOpenImmersion (inverseArm i) := by
  have := equiv_iso (R := Localization.Away (resolve i (axis i))) (S := Localization.Away (axis i))
    (resolveAway i).symm
  have := away_open (resolve i (axis i))
  unfold inverseArm
  infer_instance

private lemma inverseArm_comp : inverseArm i ≫ resolutionMap i = principal i := by
  change inverseArm i ≫ Sp.map (resolve i) = _
  rw [inverseArm, principal, ← Sp.map_comp, ← Sp.map_comp]
  apply congrArg Sp.map
  apply RingHom.ext
  intro a
  change (resolveAway i).symm (algebraMap _ _ (resolve i a)) = algebraMap _ _ a
  apply (resolveAway i).injective
  rw [RingEquiv.apply_symm_apply]
  symm
  change Localization.awayMap (resolve i) (axis i) (algebraMap _ _ a) = _
  rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

private def Z := Limits.pullback (principal i) base
private def proj : Z i ⟶ Sp D := pullback.snd (principal i) base
private def fst : Z i ⟶ Sp (Localization.Away (axis i)) := pullback.fst (principal i) base
private def liftArm : Z i ⟶ YSpec i :=
  pullback.lift (f := resolutionMap i) (g := base) (fst i ≫ inverseArm i) (proj i)
    (by rw [Category.assoc, inverseArm_comp]; exact pullback.condition)

private def toY : Z i ⟶ Y := liftArm i ≫ Glue.attachChart i
private lemma toY_comm : toY i ≫ f = proj i := by
  rw [toY, f, Category.assoc, Glue.attach_comm]
  exact pullback.lift_snd _ _ _

private instance toY_open : IsOpenImmersion (toY i) := by
  have e : IsPullback (fst i) (liftArm i) (inverseArm i) (chartMap i) := by
    have outer : IsPullback (fst i) (liftArm i ≫ contraction i)
        (inverseArm i ≫ resolutionMap i) base := by
      rw [inverseArm_comp, show liftArm i ≫ contraction i = proj i from pullback.lift_snd _ _ _]
      exact IsPullback.of_hasPullback _ _
    exact outer.of_bot (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)
  have : IsOpenImmersion (liftArm i) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) e (inverseArm_open i)
  unfold toY
  infer_instance

private lemma range_proj (x : Sp D) : x ∈ Set.range (proj i) ↔
    base x ∈ PrimeSpectrum.basicOpen (axis i) := by
  have hr : Set.range (principal i) = {p : Sp QuotientRing | p ∈ PrimeSpectrum.basicOpen (axis i)} :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away (axis i)) (axis i)
  change _ ↔ base x ∈ {p : Sp QuotientRing | p ∈ PrimeSpectrum.basicOpen (axis i)}
  rw [← hr]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨fst i z, congrArg (fun k : Z i ⟶ Sp QuotientRing => k z)
      (show fst i ≫ principal i = proj i ≫ base from pullback.condition)⟩
  · rintro ⟨a, ha⟩
    obtain ⟨z,-,hz⟩ := Scheme.Pullback.exists_preimage_pullback (f := principal i) (g := base) a x ha
    exact ⟨z,hz⟩

private lemma lands : Set.range (proj i) ⊆ Set.range j := by
  rw [j, Scheme.Opens.range_ι]
  exact fun x hx => (mem_punctured x).mpr ⟨i,(range_proj i x).mp hx⟩

private def toU : Z i ⟶ U := IsOpenImmersion.lift j (proj i) (lands i)
private lemma toU_comm : toU i ≫ j = proj i := IsOpenImmersion.lift_fac _ _ _

private instance toU_open : IsOpenImmersion (toU i) := by
  have : IsOpenImmersion (toU i ≫ j) := by
    rw [toU_comm, proj]
    exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (IsPullback.of_hasPullback (principal i) base) (principal_open i)
  exact IsOpenImmersion.of_comp _ j

private lemma cover (x : U) : ∃ i, ∃ z : Z i, toU i z = x := by
  obtain ⟨k,hk⟩ := (mem_punctured (j x)).mp x.property
  obtain ⟨z,hz⟩ := (range_proj k (j x)).mpr hk
  refine ⟨k,z, j.isOpenEmbedding.injective ?_⟩
  rw [← Scheme.Hom.comp_apply, toU_comm, hz]

private lemma smooth_proj (i : Axis) : SmoothN (proj i ≫ πX) 3 := by
  rw [← Glue.over_base (toY i) (toY_comm i)]
  exact smooth.precomp _

end Principal

/-- The original quotient away from its vertex curve is smooth, including
all points of the discriminant which lie off the vertex. -/
theorem smooth_U : SmoothN (j ≫ πX) 3 := by
  have ho (i : Axis) : SmoothN (toU i ≫ j ≫ πX) 3 := by
    rw [Glue.over_base (toU i) (toU_comm i)]
    exact smooth_proj i
  have hs : Smooth (j ≫ πX) := by
    apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro x
    obtain ⟨i,z,rfl⟩ := cover x
    have := (ho i).smooth
    exact ((toU i ≫ j ≫ πX).smoothAt z).of_open
  refine ⟨hs, fun x => ?_⟩
  obtain ⟨i,z,rfl⟩ := cover x
  simpa only [(toU i).rdim_comp, (toU i).rdim_of_etale, zero_add] using (ho i).rdim z

private lemma exc_U : Glue.exc j = ⊤ := by
  apply (support_eq_bot_iff _).mp
  rw [Glue.exc, comap_comp, support_comap]
  apply le_bot_iff.mp
  intro x hx
  exact False.elim (x.property hx)

theorem disc_U : (Glue.branchDiv j).IsCartier := by
  apply isCartier_of_openImmersion
  intro x
  obtain ⟨i,z,rfl⟩ := cover x
  refine ⟨_, toU i, inferInstance, ⟨z,rfl⟩, ?_⟩
  rw [Glue.branch_pull (toU i) (toU_comm i), ← Glue.branch_pull (toY i) (toY_comm i)]
  exact (Glue.discriminant_cartier smoothN_πY).comap _

open private stalk_descent from ConeGlue

/-- On the *original* punctured quotient the divisor of the squared ordered
volume is the discriminant. No exceptional correction remains. -/
theorem quotient_cuts : Cuts (Glue.branchDiv j) (canonical (j ≫ πX) ^ 2)
    (Glue.vol j smooth_U ^ 2) := by
  have hE : (Glue.exc j).IsCartier := by rw [exc_U]; exact isCartier_top
  have hr : (canonical (j ≫ πX)).Reg (Glue.vol j smooth_U) := by
    intro x
    exact smooth_U.cot.regAt_volume (t := fun k x => cotangent.dx _ x (Glue.ordered j k x))
      (fun k => cotangent.regAt_dx _ (by fin_cases k <;> exact (j ≫ base).regAt_spCoord _ _))
  refine ⟨hr.pow 2, fun x => ?_⟩
  obtain ⟨i,z,rfl⟩ := cover x
  have hu : IsUnit (cartierSection (Glue.exc j) (toU i z)) := by
    rw [(cuts_cartier hE).isUnit_iff, exc_U, (support_eq_bot_iff _).mpr rfl]
    exact fun h => h
  have hF : (Glue.exc (proj i)).IsCartier := by
    rw [← Glue.exc_pull (toY i) (toY_comm i)]
    exact Glue.exceptional_cartier.comap _
  obtain ⟨u,-,eu⟩ := Glue.cartier_change (toY i) (toY_comm i) Glue.exceptional_cartier hF
  have hc : Cuts (Glue.branchDiv (proj i)) (Glue.logLine (proj i) ^ 2)
      (Glue.numerator (proj i) (smooth_proj i)) := by
    refine ⟨Glue.reg_numerator _ _ hF, fun y => ?_⟩
    have h := (Glue.global_bicanonical_cuts smoothN_πY).comap (toY i)
    rw [Glue.branch_pull (toY i) (toY_comm i)] at h
    rw [h.stalk, ← Glue.numerator_pull (toY i) (toY_comm i) smooth (smooth_proj i) u eu,
      Pi.mul_apply, Pi.pow_apply, Pi.mul_apply, Ideal.span_singleton_mul_right_unit
        (((smooth.isUnit_jacobian (smooth_proj i) (Glue.over_base (toY i) (toY_comm i))
          ((toY i).etaleAt y)).mul (Pi.isUnit_iff.mp u.isUnit y)).pow 2)]
  rw [stalk_descent (toU i) (toU_comm i) smooth_U (smooth_proj i) hE hc z,
    Glue.numerator, Pi.pow_apply, Pi.mul_apply, mul_pow,
    Ideal.span_singleton_mul_right_unit (hu.pow 2), Pi.pow_apply]

/-- The canonical square has a normalized frame on the punctured quotient. -/
theorem quotient_frame : ∃ w : U.Rawˣ, (canonical (j ≫ πX) ^ 2).Reg w.val ∧
    Glue.disc j * w.val = Glue.vol j smooth_U ^ 2 := by
  simpa only [div_one] using (Glue.cuts_disc j).exists_iso quotient_cuts disc_U

theorem quotient_square : (canonical (j ≫ πX) ^ 2).Isomorphic 1 :=
  quotient_cuts.isomorphic (Glue.cuts_disc j) disc_U

/-! ## Depth along the vertex from the affine equations -/

namespace Depth

variable {R S : Type} [CommRing R] [CommRing S] {a b : R}

/-- `a` and `b` are regular, and multiplication by `b` remains injective mod `a`. -/
structure Pair (a b : R) : Prop where
  left : a ∈ R⁰
  right : b ∈ R⁰
  cancel : ∀ x : R, a ∣ b*x → a ∣ x

lemma Pair.solve (h : Pair a b) {x y : R} (e : b*x = a*y) :
    ∃ t : R, x = a*t ∧ y = b*t := by
  obtain ⟨t,ht⟩ := h.cancel x ⟨y,e⟩
  refine ⟨t,ht,(mul_cancel_left_mem_nonZeroDivisors h.left).mp ?_⟩
  rw [← e, ht, mul_left_comm]

lemma Pair.powers (h : Pair a b) (n m : ℕ) : Pair (a^n) (b^m) := by
  have hn (k : ℕ) (x : R) (e : a^k ∣ b*x) : a^k ∣ x := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [pow_succ'] at e ⊢
      obtain ⟨t,ht⟩ := h.cancel x ((dvd_mul_right _ _).trans e)
      rw [ht, mul_left_comm] at e
      rw [ht]
      obtain ⟨w,hw⟩ := e
      rw [mul_assoc] at hw
      exact mul_dvd_mul_left _ (ih t ⟨w,(mul_cancel_left_mem_nonZeroDivisors h.left).mp hw⟩)
  refine ⟨pow_mem h.left n, pow_mem h.right m, fun x hx => ?_⟩
  induction m generalizing x with
  | zero => simpa using hx
  | succ m ih => rw [pow_succ', mul_assoc] at hx; exact ih _ (hn n _ hx)

private lemma map_regular (d : R) (ha : a ∈ R⁰) :
    algebraMap R (Localization.Away d) a ∈ (Localization.Away d)⁰ :=
  IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers d) (Localization.Away d) ha

lemma Pair.localize (h : Pair a b) (d : R) :
    Pair (algebraMap R (Localization.Away d) a) (algebraMap R (Localization.Away d) b) := by
  let l := algebraMap R (Localization.Away d)
  refine ⟨map_regular d h.left, map_regular d h.right, ?_⟩
  rintro x ⟨y,he⟩
  obtain ⟨n,p,hp⟩ := IsLocalization.Away.surj d x
  obtain ⟨m,q,hq⟩ := IsLocalization.Away.surj d y
  rw [← map_pow] at hp hq
  change x * l (d^n) = l p at hp
  change y * l (d^m) = l q at hq
  have h₁ : l (b*(p*d^m)) = l (a*(q*d^n)) := by
    simp only [map_mul, ← hp, ← hq]
    rw [← mul_assoc, ← mul_assoc, show l b * x = l a * y from he]; ring
  obtain ⟨k,hk⟩ := IsLocalization.Away.exists_of_eq d h₁
  rw [mul_left_comm, mul_left_comm (d^k) a] at hk
  obtain ⟨r,hr⟩ := h.cancel _ ⟨_,hk⟩
  have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d
  have hd : IsUnit (l (d^k) * (l (d^n) * l (d^m))) := by
    simp only [map_pow]; exact (hu.pow k).mul ((hu.pow n).mul (hu.pow m))
  apply (IsUnit.dvd_mul_right hd).mp
  refine ⟨l r, ?_⟩
  calc x * (l (d^k) * (l (d^n) * l (d^m))) = l (d^k * (p*d^m)) := by
          rw [map_mul, map_mul, ← hp]; ring
       _ = _ := by rw [hr, map_mul]

open QuadraticAlgebra in
private lemma quadratic (h : Pair a b) (c d : R) :
    Pair (algebraMap R (QuadraticAlgebra R c d) a) (algebraMap R (QuadraticAlgebra R c d) b) := by
  let T := QuadraticAlgebra R c d
  have hreg {r : R} (hr : r ∈ R⁰) : algebraMap R T r ∈ T⁰ := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    rw [← Algebra.smul_def] at hx
    exact QuadraticAlgebra.ext
      ((mul_cancel_left_mem_nonZeroDivisors hr).mp (by rw [re_zero, mul_zero]; exact congrArg re hx))
      ((mul_cancel_left_mem_nonZeroDivisors hr).mp (by rw [im_zero, mul_zero]; exact congrArg im hx))
  refine ⟨hreg h.left,hreg h.right,?_⟩
  rintro x ⟨y,e⟩
  rw [← Algebra.smul_def, ← Algebra.smul_def] at e
  obtain ⟨r,hr⟩ := h.cancel x.re ⟨y.re, congrArg re e⟩
  obtain ⟨s,hs⟩ := h.cancel x.im ⟨y.im, congrArg im e⟩
  exact ⟨⟨r,s⟩, by rw [← Algebra.smul_def]; exact QuadraticAlgebra.ext hr hs⟩

open QuadraticAlgebra in
private lemma extend (h : Pair a b) (f : R →+* S) (c d : R) (z : S)
    (hz : z^2 = f c + f d*z) :
    ∃ (T : Type) (_ : CommRing T) (i : R →+* T) (g : T →+* S) (u : T),
      Pair (i a) (i b) ∧ (∀ r, g (i r) = f r) ∧ g u = z ∧ u^2 = i c + i d*u := by
  let := f.toAlgebra
  let T := QuadraticAlgebra R c d
  have hz' : z*z = c • (1 : S) + d • z := by
    rw [← sq, hz, Algebra.smul_def, Algebra.smul_def, mul_one]; rfl
  let g : T →ₐ[R] S := QuadraticAlgebra.lift ⟨z,hz'⟩
  exact ⟨T, inferInstance, algebraMap R T, g.toRingHom, ω, quadratic h c d,
    g.commutes, by change (0 : R) • (1 : S) + (1 : R) • z = z; simp, by rw [sq]; exact omega_mul_omega_eq_algebraMap⟩

open Polynomial in
private lemma plane (L : Type) [CommRing L] [IsDomain L] : Pair (X : L[X][X]) (C X) := by
  refine ⟨mem_nonZeroDivisors_of_ne_zero X_ne_zero,
    mem_nonZeroDivisors_of_ne_zero (C_ne_zero.mpr X_ne_zero), fun x hx => ?_⟩
  rw [X_dvd_iff, coeff_C_mul] at hx
  exact X_dvd_iff.mpr ((mul_eq_zero.mp hx).resolve_left X_ne_zero)

private lemma pull (i : R →+* S) (hi : Function.Injective i) (h : Pair (i a) (i b))
    (lift : ∀ x : R, i a ∣ i x → a ∣ x) : Pair a b := by
  have reg {r : R} (hr : i r ∈ S⁰) : r ∈ R⁰ := by
    rw [mem_nonZeroDivisors_iff_left] at hr ⊢
    intro x hx
    apply hi
    rw [map_zero]
    exact hr _ (by rw [← map_mul,hx,map_zero])
  refine ⟨reg h.left,reg h.right,fun x hx => lift _ (h.cancel _ ?_)⟩
  rw [← map_mul]; exact map_dvd i hx

open Polynomial in
/-- Construct the three monic extensions, with a retraction to the presented
ring, so the argument does not presume a domain or normality theorem. -/
theorem on_cover {L : Type} [CommRing L] [IsDomain L] (s : L) :
    Pair (coord s .b) (coord s .a) := by
  let l := algebraMap (Plane L) (OpenPlane L)
  let p := QuotientModel.projection s
  let A := l (C X)
  let B := l X
  let σ := l.comp (C.comp C)
  have ep (x) : p (l x) = planeMap s x := IsLocalization.Away.lift_eq _ _ _
  have ea : p A = coord s .a := by rw [show A = l (C X) from rfl, ep]; simp [planeMap]
  have eb : p B = coord s .b := by rw [show B = l X from rfl, ep]; simp [planeMap]
  have es (r) : p (σ r) = algebraMap L (Cover s) r := by
    rw [show σ r = l (C (C r)) from rfl, ep]; simp [planeMap]
  obtain ⟨ht,hc,hd,hw⟩ := coord_equations s
  have h : Pair B A := (plane L).localize (planeDen L)
  obtain ⟨T,instT,i,g,t,hT,eg,et,ht'⟩ := extend h p (-(σ s)) 1 (coord s .t) (by
    rw [map_neg,es,map_one,← ht]; ring)
  obtain ⟨V,instV,k,r,c,hV,er,ec,hc'⟩ := extend hT g (i (A^2+B^2)) 0 (coord s .c) (by
    rw [eg,map_add,map_pow,map_pow,ea,eb,map_zero,zero_mul,add_zero,hc])
  obtain ⟨W,instW,m,q,d,hW,eq,ed,hd'⟩ := extend hV r (k (i (A^2+2*B^2))) 0 (coord s .d) (by
    rw [er,eg,map_add,map_mul,map_ofNat,map_pow,map_pow,ea,eb,map_zero,zero_mul,add_zero,hd])
  let v := m.comp (k.comp i)
  have ev (u) : q (v u) = p u := by simp only [v,RingHom.comp_apply,eq,er,eg]
  have hu : IsUnit (denom A B) := by
    have el : l (planeDen L) = denom A B := by
      simp only [planeDen,denom,map_mul,map_add,map_pow,map_ofNat,map_sub,map_one,A,B]
    rw [← el]; exact IsLocalization.Away.algebraMap_isUnit _
  let w := v (↑hu.unit⁻¹)
  have ew : denom (v A) (v B) * w = 1 := by
    simpa only [w,denom,map_mul,map_add,map_pow,map_ofNat,map_sub,map_one] using
      congrArg v hu.mul_val_inv
  let x : Coord → W
    | .t => m (k t)
    | .a => v A
    | .b => v B
    | .c => m c
    | .d => d
    | .w => w
  have hx : equations ((v.comp σ) s) x := by
    refine ⟨?_,?_,?_,ew⟩
    · change m (k t) * (1-m (k t)) = m (k (i (σ s)))
      have e : t * (1-t) = i (σ s) := by
        rw [map_neg,map_one] at ht'
        linear_combination -ht'
      rw [← e,map_mul,map_mul,map_sub,map_sub,map_one,map_one]
    · change m c ^ 2 = m (k (i A)) ^ 2 + m (k (i B)) ^ 2
      rw [← map_pow,hc']; simp only [map_zero,zero_mul,add_zero,map_add,map_pow]
    · change d ^ 2 = m (k (i A)) ^ 2 + 2 * m (k (i B)) ^ 2
      rw [hd']; simp only [map_zero,zero_mul,add_zero,map_add,map_pow,map_mul,map_ofNat]
  let u := BaseChange.eval s (v.comp σ) x hx
  have eu : q.comp u = RingHom.id _ := by
    apply BaseChange.hom_ext s
    · intro a; rw [RingHom.comp_apply, RingHom.id_apply, show u _ = v (σ a) from
        BaseChange.eval_scalar s _ x hx a, ev, es]
    intro idx
    rw [RingHom.comp_apply, RingHom.id_apply, show u _ = x idx from BaseChange.eval_coord s _ x hx idx]
    cases idx with
    | t => exact (eq _).trans ((er _).trans et)
    | a => exact (ev _).trans ea
    | b => exact (ev _).trans eb
    | c => exact (eq _).trans ec
    | d => exact ed
    | w =>
      have e := congrArg q ew
      rw [map_mul,map_one] at e
      have en : q (denom (v A) (v B)) = denom (coord s .a) (coord s .b) := by
        simp only [denom,map_mul,map_add,map_pow,map_ofNat,map_sub,map_one,ev,ea,eb]
      rw [en] at e
      exact left_inv_eq_right_inv ((mul_comm _ _).trans e) hw
  have lInv : Function.LeftInverse q u := fun z => RingHom.congr_fun eu z
  refine pull u lInv.injective ?_ ?_
  · unfold u; rw [BaseChange.eval_coord,BaseChange.eval_coord]; exact hW
  · rintro z ⟨y,hy⟩
    exact ⟨q y, by simpa only [map_mul,lInv _] using congrArg q hy⟩

/-- Coordinates of the actual complex quotient ring in the tensor product model. -/
def u : D := 1 ⊗ₜ[sixthRing] axis .b
def v : D := 1 ⊗ₜ[sixthRing] axis .a

theorem on_quotient : Pair u v := by
  let s := fibreParameter ℂ
  let e := quotientFibreEquiv ℂ
  let l := (invariantRing s).val.toRingHom
  have eu : l (e u) = coord s .b := by
    change coverFibreEquiv ℂ (BaseChange.inclusion parameter sixthRing ℂ u) = _
    rw [u, BaseChange.inclusion, Algebra.TensorProduct.map_tmul]
    exact coverFibreEquiv_coord ℂ .b
  have ev : l (e v) = coord s .a := by
    change coverFibreEquiv ℂ (BaseChange.inclusion parameter sixthRing ℂ v) = _
    rw [v, BaseChange.inclusion, Algebra.TensorProduct.map_tmul]
    exact coverFibreEquiv_coord ℂ .a
  have h : Pair (l (e u)) (l (e v)) := by rw [eu,ev]; exact on_cover s
  refine pull e.toRingHom e.injective ?_ (fun x h => ?_)
  · refine pull l Subtype.val_injective h ?_
    rintro x ⟨r,hr⟩
    change l x = l (e u) * r at hr
    have he : reflection s r = r := by
      apply (mul_cancel_left_mem_nonZeroDivisors h.left).mp
      have he : reflection s (l x) = l x := x.property
      rw [hr,map_mul, show reflection s (l (e u)) = l (e u) from (e u).property] at he
      exact he
    exact ⟨⟨r,he⟩, Subtype.ext hr⟩
  · obtain ⟨r,hr⟩ := h
    exact ⟨e.symm r, e.injective (by rw [map_mul,AlgEquiv.apply_symm_apply]; exact hr)⟩

lemma open_iff (x : Sp D) : x ∈ punctured ↔ u ∉ x.asIdeal ∨ v ∉ x.asIdeal := by
  rw [mem_punctured]
  constructor
  · rintro ⟨i,hi⟩
    cases i
    · exact Or.inr hi
    · exact Or.inl hi
  · rintro (hx|hx)
    · exact ⟨.b,hx⟩
    · exact ⟨.a,hx⟩

section Hartogs

variable {T : Scheme.{0}} (p : T ⟶ Sp R) [IsOpenImmersion p]

/-- A regular function on the open restricts to a single fraction on a
principal open inside it. Restriction detects equality of elements of the
ambient ring if the denominator is regular. -/
private lemma basic (d : R) (hd : d ∈ R⁰)
    (h : ∀ x : Sp R, d ∉ x.asIdeal → x ∈ Set.range p) :
    (∀ x y : R, (∀ z : T, d ∉ (p z).asIdeal → p.spCoord x z = p.spCoord y z) → x = y) ∧
    ∀ s : T.Raw, (∀ z, T.RegAt z s) → ∃ n : ℕ, ∃ x : R, ∀ z : T,
      d ∉ (p z).asIdeal → s z * p.spCoord (d^n) z = p.spCoord x z := by
  let l := algebraMap R (Localization.Away d)
  let q := Sp.map l
  have : IsOpenImmersion q := away_open d
  have hr : Set.range q = {x : Sp R | d ∉ x.asIdeal} :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away d) d
  have hsub : Set.range q ⊆ Set.range p := by rw [hr]; exact fun x => h x
  let i := IsOpenImmersion.lift p q hsub
  have hi : i ≫ p = q := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion i := by
    have : IsOpenImmersion (i ≫ p) := by rw [hi]; infer_instance
    exact IsOpenImmersion.of_comp i p
  have H (x : R) : i.rawMap (p.spCoord x) = Sp.raw (l x) := by
    rw [← Scheme.Hom.comp_spCoord, hi]
    simpa [q, Scheme.Hom.spCoord_def] using Scheme.Hom.spCoord_comp_map (𝟙 _) l x
  constructor
  · intro x y he
    apply IsLocalization.injective (Localization.Away d) (Submonoid.powers_le.mpr hd)
    apply Sp.raw_injective
    change Sp.raw (l x) = Sp.raw (l y)
    rw [← H, ← H]
    funext z
    have hz : d ∉ (p (i z)).asIdeal := by
      rw [← Scheme.Hom.comp_apply, hi]
      have hx : q z ∈ Set.range q := ⟨z,rfl⟩
      rw [hr] at hx
      exact hx
    rw [Scheme.Hom.rawMap_apply, Scheme.Hom.rawMap_apply, he _ hz]
  · intro s hs
    obtain ⟨r,er⟩ := Sp.exists_raw (i.rawMap s) (fun z _ => (hs (i z)).map i z)
    obtain ⟨n,x,hx⟩ := IsLocalization.Away.surj d r
    rw [← map_pow] at hx
    change r * l (d^n) = l x at hx
    have he : i.rawMap (s * p.spCoord (d^n)) = i.rawMap (p.spCoord x) := by
      rw [map_mul,H,H,← er,← map_mul,hx]
    refine ⟨n,x,?_⟩
    intro z hz
    obtain ⟨t,et⟩ : p z ∈ Set.range q := by rw [hr]; exact hz
    have ez : i t = z := p.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hi, et])
    subst z
    apply (i.bijective_mapOs t).injective
    exact congrFun he t

/-- Hartogs extension on the union of the two principal opens. The proof
uses agreement of fractions in the original ring after clearing both powers. -/
theorem Pair.hartogs (h : Pair a b)
    (hp : ∀ x : Sp R, x ∈ Set.range p ↔ a ∉ x.asIdeal ∨ b ∉ x.asIdeal)
    (s : T.Raw) (hs : ∀ z, T.RegAt z s) : ∃! x : R, p.spCoord x = s := by
  obtain ⟨exta,fa⟩ := basic p a h.left (fun x hx => (hp x).mpr (.inl hx))
  obtain ⟨-,fb⟩ := basic p b h.right (fun x hx => (hp x).mpr (.inr hx))
  obtain ⟨n,x,ex⟩ := fa s hs
  obtain ⟨m,y,ey⟩ := fb s hs
  have split (z : Sp R) (hz : a*b ∉ z.asIdeal) : a ∉ z.asIdeal ∧ b ∉ z.asIdeal :=
    ⟨fun e => hz (z.asIdeal.mul_mem_right _ e), fun e => hz (z.asIdeal.mul_mem_left _ e)⟩
  have cross : b^m*x = a^n*y := by
    refine (basic p (a*b) (mul_mem h.left h.right)
      (fun z hz => (hp z).mpr (.inl (split z hz).1))).1 _ _ ?_
    intro z hz
    obtain ⟨ha,hb⟩ := split (p z) hz
    rw [map_mul,map_mul,Pi.mul_apply,Pi.mul_apply,← ex z ha,← ey z hb]
    ring
  obtain ⟨t,rfl,rfl⟩ := (h.powers n m).solve cross
  have eq (z : T) (d : R) (k : ℕ) (hz : d ∉ (p z).asIdeal)
      (he : s z * p.spCoord (d^k) z = p.spCoord (d^k*t) z) : p.spCoord t z = s z := by
    have hu : IsUnit (p.spCoord d z) := ((Sp.raw_unit_iff (p z) d).mpr hz).map (p.mapOs z)
    rw [mul_comm (d^k),map_mul,Pi.mul_apply,map_pow,Pi.pow_apply] at he
    exact (hu.pow k).mul_right_cancel he.symm
  have et : p.spCoord t = s := by
    funext z
    rcases (hp (p z)).mp ⟨z,rfl⟩ with hz|hz
    · exact eq z a n hz (ex z hz)
    · exact eq z b m hz (ey z hz)
  exact ⟨t,et,fun r er => exta r t fun z _ => congrFun (er.trans et.symm) z⟩

end Hartogs
end Depth

/-- Restriction from the complex quotient ring is bijective on functions
on the complement of the vertex. -/
theorem hartogs (s : U.Raw) (hs : ∀ z, U.RegAt z s) : ∃! x : D, j.spCoord x = s := by
  apply Depth.on_quotient.hartogs j _ s hs
  intro x
  rw [j, Scheme.Opens.range_ι]
  exact Depth.open_iff x

/-- The normalized frame generates every regular bicanonical section on the
punctured quotient with a unique coefficient in the original affine ring. -/
theorem extension {w : U.Rawˣ} (hw : (canonical (j ≫ πX) ^ 2).Reg w.val) (s : U.Raw) :
    (canonical (j ≫ πX) ^ 2).Reg s ↔ ∃! a : D, j.spCoord a * w.val = s := by
  constructor
  · intro hs
    have hr := hs.mul hw.inv
    rw [mul_inv_cancel] at hr
    obtain ⟨a,ea,ha⟩ := hartogs _ fun z => U.regAt_𝒪.mp (hr z)
    refine ⟨a, ?_, ?_⟩
    · change j.spCoord a * w.val = s
      rw [ea,mul_assoc,Units.inv_mul,mul_one]
    · intro b hb
      apply ha
      change j.spCoord b = s * ↑(w⁻¹)
      rw [← hb,mul_assoc,Units.mul_inv,mul_one]
  · rintro ⟨a,rfl,-⟩
    exact hw.left_mul (fun z => U.regAt_𝒪.mpr (j.regAt_spCoord a z))


end Index
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
end
