import TwelveStack
import PeriodLocal

/-!
# Example 5.2 on the complex points of the dyadic atlas

We give the ring maps to ℂ the topology of pointwise convergence. Evaluation at the
Legendre coordinate is an open embedding, and all regular functions are analytic in
this coordinate. The period of a point is computed by evaluating the universal j.
The very same complex points receive the integral groupoid under specialization.
-/

noncomputable section
namespace Q478.Twelve.TwelvePeriodStack

open Set Filter Topology UpperHalfPlane Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups
open CategoryTheory QuadraticAlgebra TwelveStack LegendrePeriod WeightOne
open Q478.Hodge.HodgeGrading

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

abbrev Atlas := LegendreRing →+* ℂ
abbrev Base := PeriodLocal.Legendre.base
abbrev Target := Quotient (MulAction.orbitRel 𝒮ℒ ℍ)

/-- The topology tests evaluation on every element of the localized ring. -/
scoped instance pointwise : TopologicalSpace Atlas :=
  TopologicalSpace.induced (fun x : Atlas ↦ (x : LegendreRing → ℂ)) inferInstance

def coord (x : Atlas) := x legendreCoord

theorem continuous_eval (a : LegendreRing) : Continuous (fun x : Atlas ↦ x a) :=
  (_root_.continuous_apply a).comp (show Continuous (fun x : Atlas ↦ (x : LegendreRing → ℂ)) from
    continuous_induced_dom)

theorem coord_injective : Function.Injective coord := fun _ _ h ↦
  atlasEquiv.injective (Subtype.ext h)

theorem coord_mem (x : Atlas) : coord x ∈ Base := (atlasEquiv x).property

private theorem analytic_polynomial (p : Polynomial DyadicInt) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Base ∧
      ∀ x : Atlas, x (algebraMap (Polynomial DyadicInt) LegendreRing p) = f (coord x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f, hf, ef⟩ := hp
    obtain ⟨g, hg, eg⟩ := hq
    exact ⟨fun t ↦ f t + g t, fun t ht ↦ (hf t ht).add (hg t ht),
      fun x ↦ by rw [map_add, map_add, ef, eg]⟩
  | monomial n a =>
    let i : DyadicInt →+* ℂ := (Rat.castHom ℂ).comp dyadicRing.val.toRingHom
    refine ⟨fun t ↦ i a * t ^ n, fun t _ ↦ by fun_prop, ?_⟩
    intro x
    have h : (x.comp (algebraMap (Polynomial DyadicInt) LegendreRing)).comp Polynomial.C = i := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (2 : ℤ))
      exact Subsingleton.elim _ _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    exact congrArg (fun z ↦ z * coord x ^ n) (DFunLike.congr_fun h a)

/-- All regular functions on this actual affine chart are holomorphic in the single
open coordinate, including functions involving the inverted denominator. -/
theorem analytic_regular (a : LegendreRing) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f Base ∧ ∀ x : Atlas, x a = f (coord x) := by
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj legendreDen a
  obtain ⟨f, hf, ef⟩ := analytic_polynomial p
  have hd (t : ℂ) (ht : t ∈ Base) : (t * (t - 1)) ^ n ≠ 0 := by
    obtain ⟨h₀, h₁⟩ := (legendreCurve_isElliptic_iff t).mp ht
    exact pow_ne_zero _ (mul_ne_zero h₀ (sub_ne_zero.mpr h₁))
  refine ⟨fun t ↦ f t / (t * (t - 1)) ^ n,
    fun t ht ↦ (hf t ht).div (by fun_prop) (hd t ht), ?_⟩
  intro x
  apply (eq_div_iff (hd _ (coord_mem x))).mpr
  rw [← ef]
  simpa only [legendreDen, map_mul, map_sub, map_one, map_pow, coord, legendreCoord]
    using congrArg x hp

/-- The affine analytic topology agrees with the topology of the punctured line. -/
def atlasHomeomorph : Atlas ≃ₜ ↥Base where
  toEquiv := atlasEquiv
  continuous_toFun := (continuous_eval legendreCoord).subtype_mk _
  continuous_invFun := by
    apply continuous_induced_rng.mpr
    apply continuous_pi
    intro a
    obtain ⟨f, hf, ef⟩ := analytic_regular a
    have h (t : Base) : atlasEquiv.symm t a = f t := by
      rw [ef]
      exact congrArg (fun s : Base ↦ f s) (atlasEquiv.apply_symm_apply t)
    change Continuous (fun t : Base ↦ atlasEquiv.symm t a)
    simp_rw [h]
    exact hf.continuousOn.domRestrict

theorem coord_openEmbedding : IsOpenEmbedding coord :=
  PeriodLocal.Legendre.base_open.isOpenEmbedding_subtypeVal.comp atlasHomeomorph.isOpenEmbedding

scoped instance atlasT2 : T2Space Atlas := coord_openEmbedding.isEmbedding.t2Space

/-- Period in the modular quotient, evaluated on the universal Weierstrass curve. -/
def atlasPeriod (x : Atlas) : Target := quotientJ.symm (x legendreChartJ)

theorem atlasPeriod_coord (x : Atlas) : atlasPeriod x = period (coord x) := by
  have h := legendreChartJ_specialize x
  rw [legendreCurveFiber_eq] at h
  exact congrArg quotientJ.symm h.2.2.symm

theorem continuous_period : Continuous atlasPeriod :=
  quotientJ.symm.continuous.comp (continuous_eval legendreChartJ)

theorem period_fibre_eq (p : Target) :
    {x : Atlas | atlasPeriod x = p} = {x : Atlas | x legendreChartJ = quotientJ p} := by
  ext x
  exact quotientJ.symm_apply_eq

theorem period_fibres (p : Target) :
    {x : Atlas | atlasPeriod x = p}.Finite ∧ {x : Atlas | atlasPeriod x = p}.ncard ≤ 6 ∧
    IsDiscrete {x : Atlas | atlasPeriod x = p} := by
  rw [period_fibre_eq]
  obtain ⟨h, h'⟩ := legendreChartJ_fibers (quotientJ p)
  exact ⟨h, h', h.isDiscrete⟩

/-! ## The two projections and local period charts on the same affine atlas -/

/-- Complex points of the arrow scheme `Spec (LegendreRing[z]/(z²-1))`. -/
abbrev Arrow := KummerAlg (1 : LegendreRing) →+* ℂ

def source (r : Arrow) : Atlas := r.comp (algebraMap LegendreRing _)

def target (r : Arrow) : Atlas := r.comp (algebraMap LegendreRing _)

theorem sign_sq (r : Arrow) : r ω ^ 2 = 1 := by
  rw [← map_pow, kummer_omega_sq, map_one, map_one]

/-- Reconstruct an actual ring map on the arrow scheme from the point and sign. -/
def arrow (x : Atlas) (u : ℂ) (hu : u ^ 2 = 1) : Arrow := by
  letI := x.toAlgebra
  exact (QuadraticAlgebra.lift (R := LegendreRing) (a := 1) (b := 0)
    ⟨u, by rw [← sq, hu, zero_smul, add_zero, one_smul]⟩).toRingHom

theorem source_arrow (x : Atlas) (u : ℂ) (hu : u ^ 2 = 1) : source (arrow x u hu) = x := by
  let := x.toAlgebra
  ext a
  exact AlgHom.commutes (QuadraticAlgebra.lift (R := LegendreRing) (a := 1) (b := 0)
    ⟨u, by rw [← sq, hu, zero_smul, add_zero, one_smul]⟩) a

theorem arrow_omega (x : Atlas) (u : ℂ) (hu : u ^ 2 = 1) : arrow x u hu ω = u := by
  let := x.toAlgebra
  simp [arrow]

theorem arrow_ext {r s : Arrow} (h : source r = source s) (k : r ω = s ω) : r = s := by
  let := (source r).toAlgebra
  let f : KummerAlg (1 : LegendreRing) →ₐ[LegendreRing] ℂ := ⟨r, fun _ ↦ rfl⟩
  let g : KummerAlg (1 : LegendreRing) →ₐ[LegendreRing] ℂ :=
    ⟨s, fun a ↦ DFunLike.congr_fun h.symm a⟩
  exact congrArg AlgHom.toRingHom (show f = g from QuadraticAlgebra.algHom_ext k)

/-- Both signs occur over every point of the atlas. -/
def arrowEquiv : Arrow ≃ Atlas × {u : ℂ // u ^ 2 = 1} where
  toFun r := (source r, ⟨r ω, sign_sq r⟩)
  invFun p := arrow p.1 p.2.val p.2.property
  left_inv _ := arrow_ext (source_arrow _ _ _) (arrow_omega _ _ _)
  right_inv _ := Prod.ext (source_arrow _ _ _) (Subtype.ext (arrow_omega _ _ _))

def patch (C : Chart) : Set Atlas := coord ⁻¹' C.domain

def flag (C : Chart) (x : Atlas) := C.flag (coord x)

theorem patch_open (C : Chart) : IsOpen (patch C) :=
  C.isOpen_domain.preimage coord_openEmbedding.continuous

theorem patch_cover : (⋃ C : Chart, patch C) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨h₀, h₁⟩ := (legendreCurve_isElliptic_iff _).mp (coord_mem x)
  exact mem_iUnion.mpr (exists_chart h₀ h₁)

theorem patch_image (C : Chart) : coord '' patch C = C.domain := by
  refine image_preimage_eq_of_subset ?_
  intro t ht
  let y : Base := ⟨t, (legendreCurve_isElliptic_iff _).mpr (C.valid t ht)⟩
  exact ⟨atlasHomeomorph.symm y, congrArg Subtype.val (atlasHomeomorph.apply_symm_apply y)⟩

/-- Even for a prescribed polarized flag, the local fibre in the affine topology
has at most six points. -/
theorem flag_fibres (C : Chart) (L : Submodule ℂ V) :
    {x ∈ patch C | flag C x = L}.Finite ∧ {x ∈ patch C | flag C x = L}.ncard ≤ 6 ∧
    IsDiscrete {x ∈ patch C | flag C x = L} := by
  have h := C.flag_fibers L
  have hf := h.1.preimage coord_injective.injOn
  refine ⟨hf, ?_, hf.isDiscrete⟩
  rw [← Set.ncard_image_of_injective _ coord_injective]
  exact (Set.ncard_le_ncard (show coord '' {x ∈ patch C | flag C x = L} ⊆
    {t ∈ C.domain | C.flag t = L} from by rintro _ ⟨x, hx, rfl⟩; exact hx) h.1).trans h.2.1

/-- A single isometry works on a germ for every arrow and every pair of charts. -/
theorem arrow_transition (r : Arrow) (C D : Chart)
    (hc : source r ∈ patch C) (hd : target r ∈ patch D) :
    ∃ g : 𝒮ℒ, (flag C (source r)).map (act g) = flag D (target r) ∧
      ∀ᶠ x in 𝓝 (source r), (flag C x).map (act g) = flag D x := by
  obtain ⟨g, hg⟩ := C.flag_transition D (x := coord (source r)) hc hd
  exact ⟨g, hg.self_of_nhds, coord_openEmbedding.continuous.continuousAt.eventually hg⟩

/-- Definition 1.2 for the groupoid of complex points. The holomorphic and
horizontal conditions are expressed in the global open coordinate `coord`. -/
structure LocalLifting : Prop where
  countable : Countable 𝒮ℒ
  real_isometries : ∀ (g : 𝒮ℒ) (v w : V), act g (bar v) = bar (act g v) ∧
    form (act g v) (act g w) = form v w
  open_embedding : IsOpenEmbedding coord
  cover : (⋃ C : Chart, patch C) = univ
  charts : ∀ C : Chart, IsOpen (patch C) ∧ coord '' patch C = C.domain ∧
    AnalyticOnNhd ℂ (fun t ↦ (C.lift t : ℂ)) C.domain ∧
    ∀ x ∈ patch C, orbit (C.lift (coord x)) = atlasPeriod x ∧ Polarized (flag C x) ∧
      IsCompl (flag C x) (conjugateLine (C.lift (coord x))) ∧
      HasSectionsAt (filtration C.lift) (coord x) ∧ HorizontalAt (filtration C.lift) (coord x)
  discrete : ∀ C L, {x ∈ patch C | flag C x = L}.Finite ∧
    {x ∈ patch C | flag C x = L}.ncard ≤ 6 ∧ IsDiscrete {x ∈ patch C | flag C x = L}
  arrows : ∀ r C D, source r ∈ patch C → target r ∈ patch D →
    ∃ g : 𝒮ℒ, (flag C (source r)).map (act g) = flag D (target r) ∧
      ∀ᶠ x in 𝓝 (source r), (flag C x).map (act g) = flag D x

theorem local_lifting : LocalLifting := by
  refine ⟨countable_group, fun g v w ↦ ⟨act_bar g v, WeightOne.isometry g v w⟩,
    coord_openEmbedding, patch_cover, ?_, flag_fibres, arrow_transition⟩
  intro C
  refine ⟨patch_open C, patch_image C, C.analytic, ?_⟩
  intro x hx
  exact ⟨(C.projects hx).trans (atlasPeriod_coord x).symm, polarized _, WeightOne.split _,
    WeightOne.sections (C.analytic _ hx), WeightOne.horizontal _ _⟩

/-! ## The special modular fibre and the image of the integral groupoid -/

abbrev special : Target := quotientJ.symm 1728
abbrev Special := {x : Atlas // atlasPeriod x = special}

def complexPoint (f : RationalLegendrePoint) : Atlas := (Rat.castHom ℂ).comp f.toRingHom

theorem extends_iff (f : RationalLegendrePoint) :
    f.Extends ↔ atlasPeriod (complexPoint f) = special := by
  rw [atlasPeriod_coord]
  exact extends_iff_period f

theorem special_iff (x : Atlas) : atlasPeriod x = special ↔ x legendreChartJ = 1728 :=
  quotientJ.symm.injective.eq_iff

theorem special_coords : coord '' {x | atlasPeriod x = special} = {-1, 1 / 2, 2} := by
  simp_rw [special_iff]
  rw [← legendreFiber_1728]
  exact (legendreChartJ_bijOn 1728).image_eq

theorem special_card : Nat.card Special = 3 := by
  change Nat.card ↥{x : Atlas | atlasPeriod x = special} = 3
  rw [Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ coord_injective,
    special_coords, ← legendreFiber_1728, ← legendreCurveFiber_eq]
  exact legendreCurveFiber_1728_ncard

/-- Complexification identifies the integral points with the *whole* geometric
fibre over the modular value 1728. -/
def pointEquiv : TorsorRefinement.Point ≃ Special := by
  refine Equiv.ofBijective (fun f ↦ ⟨complexPoint (genericPoint f),
    (extends_iff _).mp ⟨f, rfl⟩⟩) ⟨?_, ?_⟩
  · intro f g h
    apply legendre_point_ext
    apply Subtype.ext
    apply Rat.cast_injective (α := ℂ)
    exact congrArg (fun x : Special ↦ coord x.val) h
  · rintro ⟨x, hx⟩
    have h := legendreChartJ_specialize x
    rw [(special_iff x).mp hx, legendreCurveFiber_1728_eq_integral] at h
    obtain ⟨q, ⟨f, hf⟩, hq⟩ := h
    exact ⟨f, Subtype.ext (coord_injective ((congrArg (fun z : ℚ ↦ (z : ℂ)) hf).trans hq))⟩

abbrev Classes := Skeleton TwelveStack.Fibre

def integral : Classes ≃ IntegralClasses := stackSkeletonEquiv.symm.trans stackIntegralEquiv

theorem integral_obj (X : StackPair) : integral (toSkeleton (asObject X)) = integralValue X := by
  change stackIntegralEquiv (stackSkeletonEquiv.symm (stackSkeletonEquiv (stackClass X))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The two factors are an actual point on the analytic modular fibre and an
isomorphism class of torsors on affine tests over the dyadic ring. -/
def stackPeriodEquiv : Classes ≃ Special × TorsorClasses :=
  integral.trans (Equiv.prodCongr pointEquiv torsorEquiv.symm)

def specialize (s : Classes) : Atlas := (stackPeriodEquiv s).1.val

def twist (s : Classes) : TorsorClasses := (stackPeriodEquiv s).2

theorem specialize_obj (X : StackPair) :
    specialize (toSkeleton (asObject X)) = complexPoint (genericPoint X.1) := by
  change (pointEquiv (integral _).1).val = _
  rw [integral_obj]
  rfl

theorem twist_obj (X : StackPair) :
    twist (toSkeleton (asObject X)) = Quotient.mk torsorSetoid X.2 := by
  apply torsorEquiv.injective
  change torsorEquiv (torsorEquiv.symm (integral _).2) = _
  rw [Equiv.apply_symm_apply, integral_obj]
  rfl

theorem specialize_period (s : Classes) : atlasPeriod (specialize s) = special :=
  (stackPeriodEquiv s).1.property

/-- Every twist occurs exactly once over every point of the complex special fibre. -/
def twistsOver (x : Atlas) (hx : atlasPeriod x = special) :
    {s : Classes // specialize s = x} ≃ TorsorClasses where
  toFun s := twist s.val
  invFun F := ⟨stackPeriodEquiv.symm (⟨x, hx⟩, F), by
    rw [specialize, Equiv.apply_symm_apply]⟩
  left_inv s := by
    apply Subtype.ext
    apply stackPeriodEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (Subtype.ext s.property.symm) rfl
  right_inv F := congrArg Prod.snd (stackPeriodEquiv.apply_symm_apply (⟨x, hx⟩, F))

theorem specialize_range : range specialize = {x | atlasPeriod x = special} := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    exact specialize_period s
  · intro hx
    exact ⟨(twistsOver x hx).symm (Quotient.mk _ (kummer 1)) |>.val,
      ((twistsOver x hx).symm (Quotient.mk _ (kummer 1))).property⟩

theorem four_over (x : Atlas) (hx : atlasPeriod x = special) :
    Nat.card {s : Classes // specialize s = x} = 4 :=
  (Nat.card_congr (twistsOver x hx)).trans four_torsors

/-- This count uses the modular fibre and the torsor classification independently. -/
theorem twelve_by_period : Nat.card Classes = 12 := by
  rw [Nat.card_congr stackPeriodEquiv, Nat.card_prod, special_card, four_torsors]

/-! ## Measuring the arithmetic fibres of the analytic lifts -/

/-- Prescribing a value of a lift at the point is exactly prescribing its orbit.
This includes the ramified modular values. -/
theorem through_iff (x : Atlas) (z : ℍ) :
    (∃ C : Chart, x ∈ patch C ∧ C.lift (coord x) = z) ↔ atlasPeriod x = orbit z := by
  rw [atlasPeriod_coord]
  constructor
  · rintro ⟨C, hx, rfl⟩
    exact (C.projects hx).symm
  · intro h
    obtain ⟨h₀, h₁⟩ := (legendreCurve_isElliptic_iff _).mp (coord_mem x)
    apply exists_chart_through h₀ h₁
    rw [← quotientJ_orbit, ← h, period, Homeomorph.apply_symm_apply]

/-- Restricting the classification over a subset computes the actual preimage
on the skeleton. In particular the subset may be a single fibre of one chart. -/
def restrictEquiv (S : Set Atlas) : {s : Classes // specialize s ∈ S} ≃
    {x : Atlas // x ∈ S ∧ atlasPeriod x = special} × TorsorClasses where
  toFun s := (⟨specialize s.val, s.property, specialize_period s.val⟩, twist s.val)
  invFun p := ⟨stackPeriodEquiv.symm (⟨p.1.val, p.1.property.2⟩, p.2), by
    rw [specialize, Equiv.apply_symm_apply]
    exact p.1.property.1⟩
  left_inv s := Subtype.ext (stackPeriodEquiv.symm_apply_apply s.val)
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun a : Special × TorsorClasses ↦ a.1.val)
        (stackPeriodEquiv.apply_symm_apply (⟨p.1.val, p.1.property.2⟩, p.2))
    · exact congrArg (fun a : Special × TorsorClasses ↦ a.2) (stackPeriodEquiv.apply_symm_apply (⟨p.1.val, p.1.property.2⟩, p.2))

/-- The multiplicity of **each local flag fibre** on the twelve classes, counting
only the integral part of the geometric fibre. -/
theorem local_multiplicity (C : Chart) (L : Submodule ℂ V) :
    Nat.card {s : Classes // specialize s ∈ patch C ∧ flag C (specialize s) = L} =
      {x : Atlas | (x ∈ patch C ∧ flag C x = L) ∧ atlasPeriod x = special}.ncard * 4 := by
  let S := {x ∈ patch C | flag C x = L}
  exact (Nat.card_congr (restrictEquiv S)).trans (by
    rw [Nat.card_prod, four_torsors, ← Nat.card_coe_set_eq]
    rfl)

/-- For a prescribed Hodge line of modular value 1728, every geometric point
of the local fibre contributes exactly four distinct arithmetic classes. -/
theorem local_fourfold (C : Chart) (z : ℍ) (hz : modularJ z = 1728) :
    Nat.card {s : Classes // specialize s ∈ patch C ∧ flag C (specialize s) = line z} =
      {x ∈ patch C | flag C x = line z}.ncard * 4 := by
  have h (x : Atlas) (hx : x ∈ patch C ∧ flag C x = line z) : atlasPeriod x = special := by
    have he : C.lift (coord x) = z := line_injective hx.2
    rw [(through_iff _ _).mp ⟨C, hx.1, he⟩]
    exact quotientJ.injective (by rw [quotientJ_orbit, hz, special, Homeomorph.apply_symm_apply])
  rw [local_multiplicity]
  have e : {x : Atlas | (x ∈ patch C ∧ flag C x = line z) ∧ atlasPeriod x = special} =
      {x ∈ patch C | flag C x = line z} := by
    ext x
    exact ⟨fun k ↦ k.1, fun k ↦ ⟨k, h x k⟩⟩
  rw [e]

/-- For every integral class the possible local values are exactly *all* markings
of the modular value 1728. The chart is allowed to vary. -/
theorem stack_lift_iff (s : Classes) (z : ℍ) :
    (∃ C : Chart, specialize s ∈ patch C ∧ flag C (specialize s) = line z) ↔
      modularJ z = 1728 := by
  change (∃ C : Chart, specialize s ∈ patch C ∧ line (C.lift (coord (specialize s))) = line z) ↔ _
  simp only [line_injective.eq_iff, through_iff, specialize_period]
  rw [← quotientJ.injective.eq_iff, quotientJ_orbit, special, Homeomorph.apply_symm_apply, eq_comm]

/-! ## Trivializations at complex points and actual arrows of the stack -/

/-- The complex point used to compare two trivializations always exists. -/
theorem complex_frame (F : Torsor) : Nonempty (F.action.obj ℂ) := by
  obtain ⟨a, _, ⟨i⟩⟩ := F.representable
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap DyadicInt ℂ (a : DyadicInt))
    (by decide : 0 < (2 : ℕ))
  refine ⟨(i.app ℂ).symm ?_⟩
  change KummerAlg (a : DyadicInt) →ₐ[DyadicInt] ℂ
  exact QuadraticAlgebra.lift ⟨z, by
    rw [← sq, hz, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩

/-- With arbitrary frames at the endpoints of a groupoid arrow, its transporter
is a unique complex point of the algebraic arrow scheme. -/
theorem framed_arrow (X Y : StackPair) (e : asObject X ⟶ asObject Y)
    (v : X.2.action.obj ℂ) (w : Y.2.action.obj ℂ) :
    ∃! r : Arrow, source r = specialize (toSkeleton (asObject X)) ∧
      target r = specialize (toSkeleton (asObject Y)) ∧
      Y.2.action.act (r ω) (sign_sq r) w = (show EquivariantIso X.2.action Y.2.action from e.2).app ℂ v := by
  let i : EquivariantIso X.2.action Y.2.action := e.2
  let u := Y.2.action.diff w (i.app ℂ v)
  have hu : u ^ 2 = 1 := Y.2.action.diff_sq _ _
  let x := specialize (toSkeleton (asObject X))
  have hxy : x = specialize (toSkeleton (asObject Y)) :=
    congrArg specialize (toSkeleton_eq_toSkeleton_iff.mpr ⟨asIso e⟩)
  refine ⟨arrow x u hu, ⟨source_arrow _ _ _, (source_arrow _ _ _).trans hxy, ?_⟩, ?_⟩
  · apply Y.2.action.diff_inj w
    rw [Y.2.action.diff_act, arrow_omega]
  · rintro r ⟨hr, _, h⟩
    apply arrow_ext (hr.trans (source_arrow _ _ _).symm)
    rw [arrow_omega]
    exact (Y.2.action.diff_eq _ _ _ h).symm

/-- The natural transformation on test objects induces exactly the change of
marking required at these two ends, for any prescribed local period charts. -/
theorem stack_transition (X Y : StackPair) (e : asObject X ⟶ asObject Y) (C D : Chart)
    (hc : specialize (toSkeleton (asObject X)) ∈ patch C)
    (hd : specialize (toSkeleton (asObject Y)) ∈ patch D) :
    ∃ g : 𝒮ℒ, (flag C (specialize (toSkeleton (asObject X)))).map (act g) =
      flag D (specialize (toSkeleton (asObject Y))) ∧
      ∀ᶠ x in 𝓝 (specialize (toSkeleton (asObject X))), (flag C x).map (act g) = flag D x := by
  obtain ⟨v⟩ := complex_frame X.2
  obtain ⟨w⟩ := complex_frame Y.2
  obtain ⟨r, ⟨hr, hs, _⟩, _⟩ := framed_arrow X Y e v w
  rw [← hr] at hc ⊢
  rw [← hs] at hd ⊢
  exact arrow_transition r C D hc hd

/-! ## Compatibility with the rational output and the explicit list -/

/-- Send the skeleton to rational affine classes via the actual descent quotient. -/
def genericEquiv : Classes ≃ AffineClasses :=
  (stackSkeletonEquiv.symm.trans descentEquiv).trans TwelveDescent.affineEquiv

theorem generic_integral (s : Classes) : genericEquiv s = integralToAffineClasses (integral s) := by
  change integralToAffineClasses (TwelveDescent.integralEquiv
    (TwelveDescent.integralEquiv.symm (integral s))) = _
  rw [Equiv.apply_symm_apply]

/-- Extension of scalars as read off on *any* integral torsor and any of its
representing Kummer equations. -/
theorem generic_obj (X : StackPair) (a : DyadicIntˣ)
    (i : EquivariantIso X.2.action (roots a)) (Y : EligibleAffinePair) :
    genericEquiv (toSkeleton (asObject X)) = affineClassOf Y ↔
      genericPoint X.1 = Y.val.point ∧ Y.val.torsor.HasModel ((a : DyadicInt) : ℚ) := by
  rw [generic_integral, integral_obj, integralValue, X.2.squareClass_eq ⟨i⟩]
  exact integralToAffineClasses_eq_iff _ _ _

/-- In the comparison with rational classes, the complex specialization is
literally evaluation at the original rational point. -/
theorem generic_point (Y : EligibleAffinePair) :
    specialize (genericEquiv.symm (affineClassOf Y)) = complexPoint Y.val.point := by
  let s := genericEquiv.symm (affineClassOf Y)
  have h : integralToAffineClasses (integral s) = affineClassOf Y :=
    (generic_integral s).symm.trans (genericEquiv.apply_symm_apply _)
  change complexPoint (genericPoint (integral s).1) = _
  generalize integral s = z at h ⊢
  obtain ⟨f, c⟩ := z
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
  exact congrArg complexPoint ((integralToAffineClasses_eq_iff f a Y).mp h).1

def row (p : AffineEntry) : Classes := toSkeleton (asObject (entry p))

theorem generic_row (p : AffineEntry) : genericEquiv (row p) = listedAffineClass p := by
  rw [generic_integral, row, integral_obj, entry_value]
  change affineClassesEquiv (integralClassesEquiv.symm (integralClassesEquiv p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem row_coord (p : AffineEntry) : coord (specialize (row p)) = (p.val.1 : ℂ) := by
  rw [row, specialize_obj]
  exact congrArg (fun q : ℚ ↦ (q : ℂ)) (integral_listed_valid _ _ p.property).1.choose_spec

/-- One test using a chart, an actual marking and the four possible Kummer
models. The input is an arbitrary rational pair with no extension supplied. -/
theorem eligible_local (Y : RationalAffinePair) : Y.Eligible ↔
    (∃ C : Chart, complexPoint Y.point ∈ patch C ∧
      modularJ (C.lift (coord (complexPoint Y.point))) = 1728) ∧
    ∃ a : ℚ, (a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) ∧ Y.torsor.HasModel a := by
  constructor
  · intro h
    obtain ⟨p, hi, _⟩ := Y.eligible_iff.mp h
    obtain ⟨C, hc⟩ := mem_iUnion.mp (patch_cover.symm ▸ mem_univ (complexPoint Y.point) :
      complexPoint Y.point ∈ ⋃ C : Chart, patch C)
    have hp := (C.projects hc).trans (atlasPeriod_coord (complexPoint Y.point)).symm
    refine ⟨⟨C, hc, ?_⟩, p.val.2, ((mem_iff _ _).mp p.property).2,
      ((listedAffinePair_isIso_iff p Y).mp hi).2⟩
    rw [← quotientJ_orbit, hp, (extends_iff _).mp h.1, special, Homeomorph.apply_symm_apply]
  · rintro ⟨⟨C, hc, he⟩, a, ha, h⟩
    have hp := (C.projects hc).trans (atlasPeriod_coord (complexPoint Y.point)).symm
    have hm : ((-1 : ℚ), a) ∈ representatives := (mem_iff _ _).mpr ⟨Or.inl rfl, ha⟩
    obtain ⟨u, hu⟩ := (integral_listed_valid _ _ hm).2.1
    refine ⟨(extends_iff _).mpr ?_, Y.torsor.extends_iff.mpr ⟨u, hu.symm ▸ h⟩⟩
    rw [← hp]
    apply quotientJ.injective
    rw [quotientJ_orbit, he, special, Homeomorph.apply_symm_apply]

/-- The matching condition on *all* rational objects uses complex evaluation and
an equivariant isomorphism to the rational equation for a unit of the twist class. -/
def Matches (s : Classes) (Y : RationalAffinePair) : Prop :=
  specialize s = complexPoint Y.point ∧ ∃ a : DyadicIntˣ,
    torsorEquiv (twist s) = (a : UnitSquareClasses) ∧ Y.torsor.HasModel ((a : DyadicInt) : ℚ)

theorem Matches.eligible {s : Classes} {Y : RationalAffinePair} (h : Matches s Y) : Y.Eligible := by
  obtain ⟨hx, a, _, ha⟩ := h
  refine ⟨(extends_iff _).mpr ?_, Y.torsor.extends_iff.mpr ⟨a, ha⟩⟩
  rw [← hx, specialize_period]

theorem matches_iff (s : Classes) (Y : EligibleAffinePair) :
    Matches s Y.val ↔ genericEquiv s = affineClassOf Y := by
  have ht : torsorEquiv (twist s) = (integral s).2 := torsorEquiv.apply_symm_apply _
  have hx : specialize s = complexPoint (genericPoint (integral s).1) := rfl
  have hc : Function.Injective complexPoint := by
    intro f g he
    exact rational_legendre_point_ext (Rat.cast_injective (α := ℂ) (congrArg coord he))
  rw [Matches, hx, hc.eq_iff, ht, generic_integral]
  generalize integral s = z
  obtain ⟨f, c⟩ := z
  constructor
  · rintro ⟨he, a, ha, hm⟩
    change c = _ at ha
    rw [ha]
    exact (integralToAffineClasses_eq_iff f a Y).mpr ⟨he, hm⟩
  · intro he
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨h, k⟩ := (integralToAffineClasses_eq_iff f a Y).mp he
    exact ⟨h, a, rfl, k⟩

/-- No prechosen extension, equation, or eligibility witness is needed. -/
theorem eligible_iff_unique_class (Y : RationalAffinePair) :
    Y.Eligible ↔ ∃! s : Classes, Matches s Y := by
  constructor
  · intro h
    let Z : EligibleAffinePair := ⟨Y, h⟩
    exact (existsUnique_congr fun s ↦ matches_iff s Z).mpr
      ((Function.bijective_iff_existsUnique _).mp genericEquiv.bijective (affineClassOf Z))
  · rintro ⟨s, hs, _⟩
    exact hs.eligible

theorem matches_row (p : AffineEntry) (Y : RationalAffinePair) :
    Matches (row p) Y ↔ (listedAffinePair p).val.IsIso Y := by
  constructor
  · intro h
    let Z : EligibleAffinePair := ⟨Y, h.eligible⟩
    apply (affineClassOf_eq_iff (listedAffinePair p) Z).mp
    exact (generic_row p).symm.trans ((matches_iff _ Z).mp h)
  · intro h
    let Z : EligibleAffinePair := ⟨Y, h.eligible_iff.mp (listedAffinePair p).property⟩
    exact (matches_iff _ Z).mpr ((generic_row p).trans
      ((affineClassOf_eq_iff (listedAffinePair p) Z).mpr h))

theorem arrow_cover : KummerCover.FiniteEtaleCover LegendreRing (KummerAlg (1 : LegendreRing)) := by
  have h : IsUnit (2 : LegendreRing) := by
    simpa only [← one_add_one_eq_two, map_add, map_one] using dyadic_two_isUnit.map (algebraMap DyadicInt LegendreRing)
  exact KummerCover.finiteEtaleCover h isUnit_one

/-- The modular coordinate is the j-invariant of the specialized elliptic curve. -/
theorem universal_j (x : Atlas) :
    letI : (legendreCurve (coord x)).IsElliptic := coord_mem x
    quotientJ (atlasPeriod x) = (legendreCurve (coord x)).j ∧
    quotientJ (atlasPeriod x) = 256 * (1 - coord x + coord x ^ 2) ^ 3 /
      (coord x ^ 2 * (1 - coord x) ^ 2) := by
  let h : (legendreCurve (coord x)).IsElliptic := coord_mem x
  rw [atlasPeriod_coord]
  exact ⟨period_curve_j _, quotientJ.apply_symm_apply _⟩

/-! ## Example 5.2 -/

/-- The analytic atlas, the special fibre of the period, and the arithmetic
multiplicities for the same diagram `Classes → Atlas → Target`. -/
theorem example_5_2_stack :
    KummerCover.FiniteEtaleCover LegendreRing (KummerAlg (1 : LegendreRing)) ∧
    LocalLifting ∧ Continuous atlasPeriod ∧
    (∀ p : Target, {x : Atlas | atlasPeriod x = p}.Finite ∧
      {x : Atlas | atlasPeriod x = p}.ncard ≤ 6 ∧ IsDiscrete {x : Atlas | atlasPeriod x = p}) ∧
    (∀ x : Atlas, quotientJ (atlasPeriod x) = 256 * (1 - coord x + coord x ^ 2) ^ 3 /
      (coord x ^ 2 * (1 - coord x) ^ 2)) ∧
    range specialize = {x | atlasPeriod x = special} ∧
    coord '' range specialize = {-1, 1 / 2, 2} ∧ Nat.card Special = 3 ∧
    (∀ x : Atlas, atlasPeriod x = special → Nat.card {s : Classes // specialize s = x} = 4) ∧
    (∀ (C : Chart) (z : ℍ), modularJ z = 1728 →
      Nat.card {s : Classes // specialize s ∈ patch C ∧ flag C (specialize s) = line z} =
        {x ∈ patch C | flag C x = line z}.ncard * 4) ∧
    Nat.card (Skeleton TwelveStack.Fibre) = 12 ∧ Nat.card AffineClasses = 12 ∧
    Function.Bijective row ∧ (∀ p, genericEquiv (row p) = listedAffineClass p ∧
      coord (specialize (row p)) = (p.val.1 : ℂ) ∧ KummerCover.TrivialOver KummerCover.GenericSplitting p.val.2) ∧
    (∀ Y : RationalAffinePair, Y.Eligible ↔ ∃! s : Classes, Matches s Y) ∧
    (∀ Y : RationalAffinePair, Y.Eligible ↔ ∃! p : AffineEntry, (listedAffinePair p).val.IsIso Y) ∧
    (∀ F : Torsor, Nat.card (F ⟶ F) = 2) := by
  exact ⟨arrow_cover, local_lifting, continuous_period, period_fibres, fun x ↦ (universal_j x).2,
    specialize_range, by rw [specialize_range, special_coords], special_card, four_over,
    local_fourfold, twelve_by_period, (Nat.card_congr genericEquiv.symm).trans twelve_by_period,
    twelve_skeleton.2.1, fun p ↦ ⟨generic_row p, row_coord p, KummerCover.listed_generic_trivialized p⟩,
    eligible_iff_unique_class, RationalAffinePair.eligible_iff, two_automorphisms⟩

/-! ## Galois representatives in the sense of Definition 1.1 -/

namespace Output
open Polynomial

/-- A single splitting field over which to return all twelve atlas points. -/
def polynomial : Polynomial ℚ := (X ^ 2 - C (-1)) * (X ^ 2 - C 2)

abbrev L := polynomial.SplittingField
abbrev G := L ≃ₐ[ℚ] L

theorem galois : IsGalois ℚ L := IsGalois.mk

private theorem root_of_splits (a : L) (h : (X ^ 2 - C a).Splits) : ∃ z : L, z ^ 2 = a := by
  have hd : (X ^ 2 - C a).degree ≠ 0 := by
    rw [degree_X_pow_sub_C (by decide : 0 < (2 : ℕ))]
    norm_num
  obtain ⟨z, hz⟩ := h.exists_eval_eq_zero hd
  exact ⟨z, by simpa only [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] using hz⟩

private theorem generators : (∃ i : L, i ^ 2 = -1) ∧ (∃ d : L, d ^ 2 = 2) := by
  have h : ((X ^ 2 - C (-1 : L)) * (X ^ 2 - C (2 : L))).Splits := by
    have hs : (polynomial.map (algebraMap ℚ L)).Splits := SplittingField.splits polynomial
    change (Polynomial.map (algebraMap ℚ L) ((X ^ 2 - C (-1)) * (X ^ 2 - C 2))).Splits at hs
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C] at hs
    simpa only [map_neg, map_one, map_ofNat] using hs
  obtain ⟨hi, hd⟩ := (splits_mul (X_pow_sub_C_ne_zero (by decide : 0 < (2 : ℕ)) _)
    (X_pow_sub_C_ne_zero (by decide : 0 < (2 : ℕ)) _)).mp h
  exact ⟨root_of_splits _ hi, root_of_splits _ hd⟩

theorem exists_root (p : AffineEntry) : ∃ z : L, z ^ 2 = algebraMap ℚ L p.val.2 := by
  obtain ⟨⟨i, hi⟩, ⟨d, hd⟩⟩ := generators
  rcases ((mem_iff _ _).mp p.property).2 with h | h | h | h
  · exact ⟨1, by rw [h, map_one, one_pow]⟩
  · exact ⟨i, by rw [h, map_neg, map_one, hi]⟩
  · exact ⟨d, by rw [h, map_ofNat, hd]⟩
  · exact ⟨i * d, by rw [h, map_neg, map_ofNat, mul_pow, hi, hd, neg_one_mul]⟩

def z (p : AffineEntry) := (exists_root p).choose

theorem z_sq (p : AffineEntry) : z p ^ 2 = algebraMap ℚ L p.val.2 := (exists_root p).choose_spec

theorem z_ne (p : AffineEntry) : z p ≠ 0 := by
  intro h
  have he := z_sq p
  rw [h, zero_pow (by decide : (2 : ℕ) ≠ 0)] at he
  exact (affine_twelve_classes.2.2.1 p.val p.property).2.2.choose.ne_zero
    ((algebraMap ℚ L).injective (he.symm.trans (map_zero _).symm))

/-- A point of the actual Kummer algebra of this row over the common field. -/
def frame (p : AffineEntry) : KummerAlg p.val.2 →ₐ[ℚ] L :=
  QuadraticAlgebra.lift ⟨z p, by
    rw [← sq, z_sq, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩

theorem frame_omega (p : AffineEntry) : frame p ω = z p := by simp [frame]

def sign (p : AffineEntry) (σ : G) : L := σ (z p) / z p

theorem sign_sq (p : AffineEntry) (σ : G) : sign p σ ^ 2 = 1 := by
  rw [sign, div_pow, ← map_pow, z_sq, AlgEquiv.commutes]
  exact div_self ((z_sq p) ▸ pow_ne_zero 2 (z_ne p))

theorem sign_mul (p : AffineEntry) (σ : G) : sign p σ * z p = σ (z p) :=
  div_mul_cancel₀ _ (z_ne p)

/-- The sign carries the chosen section of the torsor to its Galois translate. -/
theorem translates (p : AffineEntry) (σ : G) :
    muTwoAct (sign p σ) (sign_sq p σ) (frame p) = σ.toAlgHom.comp (frame p) := by
  apply QuadraticAlgebra.algHom_ext
  rw [muTwoAct_omega, AlgHom.comp_apply, frame_omega]
  exact sign_mul p σ

theorem cocycle (p : AffineEntry) (σ τ : G) : sign p (σ * τ) = sign p σ * σ (sign p τ) := by
  apply mul_right_cancel₀ (z_ne p)
  rw [sign_mul, mul_comm (sign p σ), mul_assoc, sign_mul, ← map_mul, sign_mul, AlgEquiv.mul_apply]

/-- Forget the chosen frame and retain the atlas point and the descent arrows. -/
def point (p : AffineEntry) : LegendreRing →+* L :=
  (algebraMap ℚ L).comp (listedAffinePair p).val.point.toRingHom

def descentArrow (p : AffineEntry) (σ : G) : KummerAlg (1 : LegendreRing) →+* L := by
  letI := (point p).toAlgebra
  exact (QuadraticAlgebra.lift (R := LegendreRing) (a := 1) (b := 0)
    ⟨sign p σ, by rw [← sq, sign_sq, zero_smul, add_zero, one_smul]⟩).toRingHom

theorem arrow_base (p : AffineEntry) (σ : G) :
    (descentArrow p σ).comp (algebraMap LegendreRing _) = point p := by
  let := (point p).toAlgebra
  ext a
  exact AlgHom.commutes (QuadraticAlgebra.lift (R := LegendreRing) (a := 1) (b := 0)
    ⟨sign p σ, by rw [← sq, sign_sq, zero_smul, add_zero, one_smul]⟩) a

theorem arrow_sign (p : AffineEntry) (σ : G) : descentArrow p σ ω = sign p σ := by
  let := (point p).toAlgebra
  simp [descentArrow]

theorem point_fixed (p : AffineEntry) (σ : G) : σ.toRingEquiv.toRingHom.comp (point p) = point p := by
  ext a
  exact σ.commutes ((listedAffinePair p).val.point a)

/-- Extend the equations of the descent arrow along any complex embedding. -/
def complexArrow (ι : L →ₐ[ℚ] ℂ) (p : AffineEntry) (σ : G) : Arrow :=
  ι.toRingHom.comp (descentArrow p σ)

theorem complex_base (ι : L →ₐ[ℚ] ℂ) (p : AffineEntry) (σ : G) :
    source (complexArrow ι p σ) = specialize (row p) := by
  apply coord_injective
  rw [row_coord]
  change ι (((descentArrow p σ).comp (algebraMap LegendreRing _)) legendreCoord) = _
  rw [arrow_base]
  change ι (algebraMap ℚ L ((listedAffinePair p).val.point legendreCoord)) = _
  rw [ι.commutes, listedAffinePair_coord]
  rfl

/-- Equal signs on the whole Galois group force the quotient of the two chosen
roots to be rational. Thus the four Kummer characters are genuinely different. -/
theorem sign_separates (p q : AffineEntry) (h : ∀ σ, sign p σ = sign q σ) :
    p.val.2 = q.val.2 := by
  let := galois
  have hfix (σ : G) : σ (z p / z q) = z p / z q := by
    have hn : sign q σ ≠ 0 := by
      intro he
      have hs := sign_sq q σ
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
      exact zero_ne_one hs
    rw [map_div₀ σ, ← sign_mul p σ, ← sign_mul q σ, h σ, mul_div_mul_left _ _ hn]
  obtain ⟨a, ha⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (z p / z q)).mpr hfix
  apply square_unique p.val.2 q.val.2 a ((mem_iff _ _).mp p.property).2
    ((mem_iff _ _).mp q.property).2
  apply (algebraMap ℚ L).injective
  rw [map_mul, map_pow, ha, ← z_sq p, ← z_sq q, div_pow, mul_div_cancel₀ _ (pow_ne_zero 2 (z_ne q))]

theorem output_injective : Function.Injective (fun p ↦ (point p, descentArrow p)) := by
  intro p q h
  apply Subtype.ext
  apply Prod.ext
  · apply (algebraMap ℚ L).injective
    rw [← listedAffinePair_coord p, ← listedAffinePair_coord q]
    exact DFunLike.congr_fun (show point p = point q from congrArg Prod.fst h) legendreCoord
  · apply sign_separates
    intro σ
    rw [← arrow_sign p σ, ← arrow_sign q σ]
    exact DFunLike.congr_fun (congrFun (show descentArrow p = descentArrow q from
      congrArg Prod.snd h) σ) ω

/-- An isomorphism of two outputs is an actual arrow over the splitting field,
with the descent square commuting on the generator of μ₂. -/
def Compatible (p q : AffineEntry) : Prop :=
  ∃ r : KummerAlg (1 : LegendreRing) →+* L,
    r.comp (algebraMap LegendreRing _) = point p ∧
    r.comp (algebraMap LegendreRing _) = point q ∧
    ∀ σ : G, r ω * descentArrow p σ ω = descentArrow q σ ω * σ (r ω)

/-- Arbitrary changes of frame do not identify distinct rows. -/
theorem compatible_iff (p q : AffineEntry) : Compatible p q ↔ p = q := by
  constructor
  · rintro ⟨r, hp, hq, h⟩
    have hs : r ω ^ 2 = 1 := by rw [← map_pow, kummer_omega_sq, map_one, map_one]
    have hn : r ω ≠ 0 := by
      intro he
      rw [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hs
      exact zero_ne_one hs
    apply Subtype.ext
    apply Prod.ext
    · apply (algebraMap ℚ L).injective
      rw [← listedAffinePair_coord p, ← listedAffinePair_coord q]
      exact DFunLike.congr_fun (hp.symm.trans hq) legendreCoord
    · apply sign_separates
      intro σ
      have hf : σ (r ω) = r ω := by
        rcases sq_eq_one_iff.mp hs with he | he <;> simp only [he, map_neg, map_one]
      apply mul_left_cancel₀ hn
      rw [← arrow_sign, ← arrow_sign, h σ, hf, mul_comm]
  · rintro rfl
    refine ⟨descentArrow p 1, arrow_base _ _, arrow_base _ _, ?_⟩
    intro σ
    have he : sign p 1 = 1 := div_self (z_ne p)
    rw [arrow_sign p 1, he, map_one, one_mul, mul_one]

/-- A common finite Galois realization of the classified objects. Each arrow
sends a chosen Kummer point to its conjugate, and every complex embedding gives
an arrow at the very same atlas point as the integral specialization. -/
theorem galois_output :
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nonempty (L →ₐ[ℚ] ℂ) ∧
    Function.Bijective row ∧ (∀ p q : AffineEntry, Compatible p q ↔ p = q) ∧
    ∀ (p : AffineEntry) (σ : G),
      σ.toRingEquiv.toRingHom.comp (point p) = point p ∧
      (descentArrow p σ).comp (algebraMap LegendreRing _) = point p ∧
      descentArrow p σ ω = sign p σ ∧
      muTwoAct (sign p σ) (sign_sq p σ) (frame p) = σ.toAlgHom.comp (frame p) ∧
      (∀ τ : G, descentArrow p (σ * τ) ω = descentArrow p σ ω * σ (descentArrow p τ ω)) ∧
      ∀ ι : L →ₐ[ℚ] ℂ, source (complexArrow ι p σ) = specialize (row p) ∧
        target (complexArrow ι p σ) = specialize (row p) ∧
        atlasPeriod (source (complexArrow ι p σ)) = special := by
  refine ⟨inferInstance, galois, ⟨IsAlgClosed.lift⟩, twelve_skeleton.2.1, compatible_iff,
    fun p σ ↦ ⟨point_fixed p σ, arrow_base p σ, arrow_sign p σ, translates p σ, ?_,
      fun ι ↦ ⟨complex_base ι p σ, complex_base ι p σ, ?_⟩⟩⟩
  · intro τ
    simp only [arrow_sign, cocycle]
  · rw [complex_base, specialize_period]

end Output
end Q478.Twelve.TwelvePeriodStack
