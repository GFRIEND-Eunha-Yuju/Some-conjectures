import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs
import SurfaceJoint
import ConePeriodJoint
import ConeCanonicalClass

/-!
# Theorem 7.1 on the two explicit models over Z[1/6]

The conductor and the vertex have the same integral parameter scheme. We compare
both maps on all its unit sections, including the quarter section. Rational
factorization through the two finite covers and local analytic lifting to Siegel
space are different questions. The latter is tested on the original bases.
-/

noncomputable section
namespace Q478.TheoremSeven

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections
open Q478.Cone.QuotientModel Q478.Cone.QuotientModel.Resolution.ComplexCharts
open Q478.Twelve.LegendreProduct Q478.Hodge.HodgeGrading
open scoped TensorProduct

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

/-! ## One closed multiplicative group in both models -/

/-- Change from the localization presentation of the conductor to Laurent polynomials. -/
def conductorLaurent : Base Ground ≃ₐ[Polynomial Ground] Laurent :=
  IsLocalization.algEquiv (Submonoid.powers (Polynomial.X : Polynomial Ground)) _ _

theorem conductor_s : conductorLaurent (Q478.Branch.Surface.sCoord Ground) = parameter := by
  rw [Q478.Branch.Surface.sCoord, AlgEquiv.commutes, LaurentPolynomial.algebraMap_eq_toLaurent,
    Polynomial.toLaurent_X]
  rfl

theorem conductor_const (r : Ground) :
    conductorLaurent (baseConst Ground r) = algebraMap Ground Laurent r := by
  rw [baseConst, RingHom.comp_apply, AlgEquiv.commutes, LaurentPolynomial.algebraMap_eq_toLaurent,
    Polynomial.toLaurent_C]
  rfl

def conductor : Sp Laurent ⟶ XSpec Ground :=
  Sp.map (conductorLaurent.toAlgHom.toRingHom.comp (restrictX Ground sixUnit))

def vertex : Sp Laurent ⟶ Sp QuotientRing := Sp.map vertexMap.toRingHom

def unitSection (u : Groundˣ) : Sp Ground ⟶ Sp Laurent := Sp.map (atUnit u).toRingHom

def surfaceAt (u : Groundˣ) : Sp ℚ ⟶ XSpec Ground :=
  Sp.map (sixthRing.subtype.comp (Sections.sectionAt u))

theorem conductor_closed : IsClosedImmersion conductor :=
  IsClosedImmersion.spec_of_surjective _ (conductorLaurent.surjective.comp
    (restrictX_surjective Ground sixUnit))

theorem conductor_over : conductor ≫ pX Ground = Spec.algebraMap Ground Laurent := by
  change Sp.map _ ≫ Sp.map (constX Ground) = Sp.map _
  rw [← Sp.map_comp]
  apply congrArg Sp.map
  exact RingHom.ext fun r => by
    simp only [RingHom.comp_apply, restrictX_const]; exact conductor_const r

theorem vertex_over : vertex ≫ Spec.algebraMap Ground QuotientRing = Spec.algebraMap Ground Laurent := by
  change Sp.map _ ≫ Sp.map (algebraMap Ground QuotientRing) = Sp.map _
  rw [← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext fun r => vertexMap.commutes r)

theorem unit_over (u : Groundˣ) : unitSection u ≫ Spec.algebraMap Ground Laurent = 𝟙 _ := by
  change Sp.map _ ≫ Sp.map (algebraMap Ground Laurent) = _
  have e : (atUnit u).toRingHom.comp (algebraMap Ground Laurent) = RingHom.id _ :=
    RingHom.ext fun r => (atUnit u).commutes r
  rw [← Sp.map_comp, e, Sp.map_id]

theorem conductor_section (u : Groundˣ) :
    unitSection u ≫ conductor = Sp.map (Sections.sectionAt u) := by
  have e : (atUnit u).toRingHom.comp conductorLaurent.toAlgHom.toRingHom =
      atBase (RingHom.id Ground) (u : Ground) u.isUnit := by
    apply base_ext
    · intro r
      rw [atBase_const]
      change atUnit u (conductorLaurent (baseConst _ _)) = r
      rw [conductor_const]; exact (atUnit u).commutes r
    · rw [atBase_s]
      change atUnit u (conductorLaurent _) = _
      rw [conductor_s]
      change LaurentPolynomial.eval₂ (RingHom.id Ground) u (LaurentPolynomial.T 1) = _
      rw [LaurentPolynomial.eval₂_T, zpow_one]
  rw [unitSection, conductor, ← Sp.map_comp, ← RingHom.comp_assoc, e]; rfl

theorem vertex_section (u : Groundˣ) : unitSection u ≫ vertex = PeriodJoint.sectionAt u := by
  rw [unitSection, vertex, ← Sp.map_comp]; rfl

theorem common_generic (u : Groundˣ) :
    Spec.algebraMap Ground ℚ ≫ unitSection u ≫ conductor = surfaceAt u ∧
    Spec.algebraMap Ground ℚ ≫ unitSection u ≫ vertex = PeriodJoint.genericAt u := by
  rw [conductor_section, vertex_section, surfaceAt, Sp.map_comp]; exact ⟨rfl, rfl⟩

theorem surface_extends (u : Groundˣ) : Joint.Extends (surfaceAt u) := by
  have h : (unitSection u ≫ conductor) ≫ pX Ground = 𝟙 _ := by
    rw [Category.assoc, conductor_over, unit_over]
  refine ⟨?_, _, h, (common_generic u).1⟩
  rw [← (common_generic u).1, Category.assoc, Category.assoc, conductor_over, unit_over,
    Category.comp_id]

theorem surface_coords (u : Groundˣ) :
    (Fibre.coordsX (Joint.complexify (surfaceAt u))).val =
      Q478.Twelve.LegendreProduct.Surface.singular (PeriodJoint.value u) := by
  rw [Joint.x_coordinates, Joint.complexify, Equiv.apply_symm_apply, surfaceAt, Sp.pre_map]
  simp only [RingHom.comp_apply, sectionAt_s, sectionAt_u, sectionAt_z, map_ofNat, map_zero]
  rfl

/-- Over the common closed curve the two rational factorization problems agree. -/
theorem common_cover (u : Groundˣ) :
    (∃ y, y ≫ π Ground = surfaceAt u) ↔
      ∃ z, z ≫ quotientProjection = PeriodJoint.genericAt u := by
  rw [PeriodJoint.cover_iff]
  let x := sixthRing.subtype.comp (Sections.sectionAt u)
  have hs : x (sX Ground) = algebraMap Ground ℚ (u : Ground) := by
    rw [show x = _ from rfl, RingHom.comp_apply, sectionAt_s]; rfl
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective y
    change Sp.map φ.hom ≫ Sp.map (ν Ground) = Sp.map x at hy
    rw [← Sp.map_comp] at hy
    have he := congrArg Sp.pre hy
    rw [Sp.pre_map, Sp.pre_map] at he
    exact ⟨_, (fibre_coordinates (x := x) (y := φ.hom) he).1.trans hs⟩
  · rintro ⟨t, ht⟩
    have he : t * (1-t) = x (sX Ground) := ht.trans hs.symm
    have hy : (yAt x t he).comp (ν Ground) = x := yAt_mem _ _ _ (by
      simp only [x, RingHom.comp_apply, sectionAt_u, sectionAt_z, map_ofNat, map_zero,
        sub_self, zero_mul])
    refine ⟨Sp.map (yAt x t he), ?_⟩
    change Sp.map _ ≫ Sp.map (ν Ground) = Sp.map x
    rw [← Sp.map_comp, hy]

/-! ## A uniform local lifting condition for both genera -/

section Analytic
open PolarizedOrbit (Siegel SiegelTarget siegelQuotient grading ofSiegel siegel_horizontal)

variable {n : ℕ} {T : Type} [TopologicalSpace T] [Plots T]

def Lift (f : T → SiegelTarget n) (x : T) : Prop :=
  ∃ Z : T → Siegel n, (∀ j k, HolAt (fun y => (Z y).val j k) x) ∧
    ∀ᶠ y in 𝓝 x, f y = siegelQuotient (Z y)

/-- A single holomorphic matrix germ. Every finite-dimensional holomorphic
plot through the point has horizontal filtration on a neighbourhood. -/
def Horizontal (f : T → SiegelTarget n) (x : T) : Prop :=
  ∃ Z : T → Siegel n, (∀ j k, HolAt (fun y => (Z y).val j k) x) ∧
    (∀ᶠ y in 𝓝 x, f y = siegelQuotient (Z y)) ∧
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] [Plots E] [IsHolModel E] (p : E → T) (a : E),
      p a = x → HolAt p a → ∀ᶠ b in 𝓝 a,
        HasSectionsAt (fun c => (grading (ofSiegel (Z (p c)))).step) b ∧
        HorizontalAt (fun c => (grading (ofSiegel (Z (p c)))).step) b ∧
        f (p b) = siegelQuotient (Z (p b))

theorem horizontal_iff (f : T → SiegelTarget n) (x : T) : Horizontal f x ↔ Lift f x := by
  constructor
  · rintro ⟨Z, hZ, he, _⟩; exact ⟨Z, hZ, he⟩
  rintro ⟨Z, hZ, he⟩
  refine ⟨Z, hZ, he, ?_⟩
  intro E _ _ _ _ _ _ p a e hp
  subst x
  have h : ∀ᶠ b in 𝓝 a, ∀ j k, AnalyticAt ℂ (fun c => (Z (p c)).val j k) b :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      ((hZ j k).comp (f := p) hp).analyticAt.eventually_analyticAt
  filter_upwards [h, hp.continuousAt.eventually he] with b hb hbe
  obtain ⟨hs, ht⟩ := siegel_horizontal (Z := Z ∘ p) hb
  exact ⟨hs, ht, hbe⟩

/-- The obstruction is on the original space. The fibre condition on the
composite is deliberately kept separate since it differs in the two examples. -/
structure PeriodMap {Y : Type} [TopologicalSpace Y] [Plots Y] (r : Y → T)
    (f : T → SiegelTarget n) (x : T) : Prop where
  onto : Function.Surjective r
  hol : ∀ y, HolAt r y
  continuous : Continuous f
  finite : ∀ q, {t | f t = q}.Finite
  resolved : ∀ y, Horizontal (f ∘ r) y
  obstructed : ¬ Lift f x
  locus : ∀ t, Lift f t ↔ t ≠ x

theorem surface_surjective : Function.Surjective Fibre.normalize := by
  intro x
  have h : {y : Fibre.YAn | Fibre.normalize y = x}.ncard ≠ 0 := by
    rw [Fibre.normalize_count]; split <;> decide
  by_contra hn
  have he : {y : Fibre.YAn | Fibre.normalize y = x} = ∅ :=
    Set.eq_empty_of_forall_notMem (fun y hy => hn ⟨y, hy⟩)
  exact h (by rw [he, Set.ncard_empty])

theorem surface_period : PeriodMap Fibre.normalize Joint.siegel
    (Joint.complexify (surfaceAt PeriodJoint.quarterUnit)) := by
  change PeriodMap _ _ (Joint.complexify Joint.quarterGeneric)
  rw [Joint.quarter_complex]
  exact ⟨surface_surjective, (π ℂ).regAt_an (π_over ℂ), Joint.continuous_siegel,
    fun q => (Joint.finite_siegel q).1, fun y => (horizontal_iff _ _).mpr (Joint.resolved_siegel y),
    Joint.branch_no_siegel, Joint.siegel_germ_iff⟩

theorem cone_period : PeriodMap PeriodJoint.down PeriodJoint.siegel
    (PeriodJoint.complexify (PeriodJoint.genericAt PeriodJoint.quarterUnit)) := by
  rw [PeriodJoint.quarter_branch]
  exact ⟨PeriodJoint.down_surjective, PeriodJoint.hol_down, PeriodJoint.continuous_siegel,
    PeriodJoint.finite_siegel, fun y => (horizontal_iff _ _).mpr
      ((PeriodJoint.horizontal_iff _ _).mp (PeriodJoint.glued_horizontal y)),
    fun h => (PeriodJoint.siegel_germ_iff _).mp h rfl, PeriodJoint.siegel_germ_iff⟩

end Analytic

abbrev sx (u : Groundˣ) := Joint.complexify (surfaceAt u)
abbrev cx (u : Groundˣ) := PeriodJoint.complexify (PeriodJoint.genericAt u)

theorem surface_branch_iff (u : Groundˣ) :
    sx u = Fibre.branchPoint ↔ PeriodJoint.value u = 1/4 := by
  have h := surface_coords u
  have hb := Fibre.disc_coords (by norm_num : (1/4 : ℂ) ≠ 0)
  change (Fibre.coordsX (sx u)).val = _ at h
  change (Fibre.coordsX Fibre.branchPoint).val = _ at hb
  constructor
  · intro e; rw [e, hb] at h; exact congrArg Prod.fst h.symm
  · intro e; apply Fibre.xEquiv.injective; apply Subtype.ext
    change (Fibre.coordsX (sx u)).val = (Fibre.coordsX Fibre.branchPoint).val
    rw [h, hb, e]

theorem cone_branch_iff (u : Groundˣ) :
    cx u = ComplexFibre.branchPoint ↔ PeriodJoint.value u = 1/4 := by
  constructor
  · intro e
    have h := PeriodJoint.unit_coords u
    change (ComplexFibre.coordEquiv (cx u)).val = _ at h
    rw [e, ComplexFibre.branch_coords] at h
    exact congrArg (fun v => v.1.1) h.symm
  · intro e; rw [cx, PeriodJoint.unit_vertex, e]; rfl

/-- The analytic lifting tests on the two curves coincide, including at the
branch value where the finite covers themselves do have a rational point. -/
theorem common_lift (u : Groundˣ) :
    (Horizontal Joint.siegel (sx u) ↔ PeriodJoint.value u ≠ 1/4) ∧
    (Horizontal PeriodJoint.siegel (cx u) ↔ PeriodJoint.value u ≠ 1/4) := by
  rw [horizontal_iff, horizontal_iff]
  exact ⟨(Joint.siegel_germ_iff _).trans (not_congr (surface_branch_iff u)),
    (PeriodJoint.siegel_germ_iff _).trans (not_congr (cone_branch_iff u))⟩

/-- A symmetric function of the elliptic factors, valid even when entries coincide. -/
private theorem coarse_sum {n : ℕ} {a b : Fin n → ℂ} (h : coarse a = coarse b) :
    ∑ i, a i = ∑ i, b i := by
  obtain ⟨σ, hσ⟩ := coarse_eq_iff.mp h
  exact (Finset.sum_congr rfl (fun i _ => hσ i)).trans (Equiv.sum_comp σ b)

theorem surface_value_iff (u v : Groundˣ) :
    Joint.siegel (sx u) = Joint.siegel (sx v) ↔
      branchJ (PeriodJoint.value u) = branchJ (PeriodJoint.value v) := by
  rw [Joint.siegel_eq_iff, Fibre.period, Fibre.period, sx, sx, surface_coords, surface_coords]
  change coarse ![branchJ (PeriodJoint.value u), legendreJ 3] =
    coarse ![branchJ (PeriodJoint.value v), legendreJ 3] ↔ _
  constructor
  · intro h; simpa [Fin.sum_univ_two] using coarse_sum h
  · intro h; rw [h]

theorem cone_value_iff (u v : Groundˣ) :
    PeriodJoint.siegel (cx u) = PeriodJoint.siegel (cx v) ↔
      branchJ (PeriodJoint.value u) = branchJ (PeriodJoint.value v) := by
  rw [cx, cx, PeriodJoint.vertex_period, PeriodJoint.vertex_period,
    (PolarizedOrbit.orbitHomeomorph 3).injective.eq_iff, (PolarizedOrbit.compare 3).injective.eq_iff]
  constructor
  · intro h; simpa [Fin.sum_univ_succ] using coarse_sum h
  · intro h; rw [h]

/-- The two maps to different full Siegel quotients induce exactly the same
partition on the common integral parameter scheme's unit sections. -/
theorem same_period_fibres (u v : Groundˣ) :
    Joint.siegel (sx u) = Joint.siegel (sx v) ↔
      PeriodJoint.siegel (cx u) = PeriodJoint.siegel (cx v) :=
  (surface_value_iff u v).trans (cone_value_iff u v).symm

/-! ## Normality across the vertex of the complex fibre -/

section Normal
open scoped nonZeroDivisors
open Index

variable {R : Type} [CommRing R]

/-- Denominators for an element of the total quotient ring. -/
private def denominators (x : FractionRing R) : Ideal R where
  carrier := {r | ∃ a : R, x * algebraMap R (FractionRing R) r = algebraMap R _ a}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v, by rw [map_add, mul_add, hu, hv, map_add]⟩
  smul_mem' := by
    rintro a b ⟨v,hv⟩
    exact ⟨a*v, by rw [smul_eq_mul, map_mul, mul_left_comm, hv, map_mul]⟩

/-- Local integral closedness supplies a denominator outside the given prime,
including for rings where the localization map need not be injective. -/
private theorem escapes {x : FractionRing R} (hx : _root_.IsIntegral R x)
    (P : Ideal R) [P.IsPrime] [IsIntegrallyClosed (Localization.AtPrime P)] :
    ¬ denominators x ≤ P := by
  let S := Localization.AtPrime P
  let K := FractionRing S
  let f : FractionRing R →ₐ[R] K := IsLocalization.liftAlgHom (M := R⁰)
    (f := Algebra.ofId R K) (fun b => by
      change IsUnit (algebraMap R K b.val)
      rw [IsScalarTower.algebraMap_apply R S K]
      exact IsLocalization.map_units K (⟨_, IsLocalization.nonZeroDivisors_le_comap
        P.primeCompl S b.property⟩ : S⁰))
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral
    (show _root_.IsIntegral S (f x) from (hx.map f).tower_top)
  obtain ⟨⟨a,b⟩,h⟩ := IsLocalization.surj (nonZeroDivisors R) x
  obtain ⟨⟨c,d⟩,e⟩ := IsLocalization.surj P.primeCompl y
  have h' : y * algebraMap R S b.val = algebraMap R S a := by
    apply IsFractionRing.injective S K
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    simpa only [map_mul, f.commutes] using congrArg f h
  have he : algebraMap R S (a*d.val) = algebraMap R S (c*b.val) := by
    rw [map_mul, map_mul, ← h', ← e, mul_right_comm]
  obtain ⟨t,ht⟩ := (IsLocalization.eq_iff_exists P.primeCompl S).mp he
  intro hp
  apply (t*d).property
  apply hp
  refine ⟨t.val*c, ?_⟩
  apply (IsLocalization.map_units (FractionRing R) b).mul_left_cancel
  rw [← mul_assoc, mul_comm _ x, h]
  change algebraMap R (FractionRing R) a * algebraMap R _ (t.val * d.val) = _
  rw [← map_mul, ← map_mul]
  apply congrArg (algebraMap R (FractionRing R))
  simpa only [mul_assoc, mul_left_comm, mul_comm] using ht

/-- A two-element regular sequence suffices to fill the missing closed set. -/
private theorem fill {a b : R} (h : Index.Depth.Pair a b)
    (hU : ∀ (P : Ideal R) [P.IsPrime], a ∉ P ∨ b ∉ P →
      IsIntegrallyClosed (Localization.AtPrime P)) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  have rad (d : R) (hd : d = a ∨ d = b) : d ∈ (denominators x).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hp,hP⟩
    by_contra hn
    have := hU P (by rcases hd with rfl|rfl; exact Or.inl hn; exact Or.inr hn)
    exact escapes hx P hp
  obtain ⟨n,u,hu⟩ := rad a (Or.inl rfl)
  obtain ⟨m,v,hv⟩ := rad b (Or.inr rfl)
  have cross : b^m * u = a^n * v := by
    apply IsFractionRing.injective R (FractionRing R)
    rw [map_mul, map_mul, ← hu, ← hv]; ring
  obtain ⟨t,ht,_⟩ := (h.powers n m).solve cross
  refine ⟨t, ?_⟩
  apply (IsLocalization.map_units (FractionRing R) (⟨a^n,(h.powers n m).left⟩ : R⁰)).mul_left_cancel
  change algebraMap R (FractionRing R) (a^n) * algebraMap R _ t = algebraMap R _ (a^n) * x
  rw [mul_comm _ x, hu, ht, map_mul]

/-- No normality or domain assumption on the cone cover. The punctured
quotient is smooth and the two invariant axes give the required depth. -/
theorem complex_integrallyClosed : IsIntegrallyClosed ComplexFibre.D := by
  apply fill Index.Depth.on_quotient
  intro P hP h
  let x : Sp ComplexFibre.D := ⟨P,hP⟩
  let z : Index.U := ⟨x,(Index.Depth.open_iff x).mpr h⟩
  have := Index.smooth_U.smooth
  have := normal_of_smooth (Index.j ≫ πX) z
  let e := RingEquiv.ofBijective (Index.j.mapOs z) (Index.j.bijective_mapOs z)
  exact IsIntegrallyClosed.of_equiv (e.symm.trans (Sp.osEquiv x))

end Normal

/-! ## The same sections, obstructions and exceptional fibres -/

theorem exceptional_at_unit (u : Groundˣ) :
    (cx u).val.support ∈ Glue.vertexIdealX.support ∧
    ¬ {z : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down z) =
      PeriodJoint.siegel (cx u)}.Countable := by
  have h : (cx u).val.support ∈ Glue.vertexIdealX.support := by
    rw [PeriodJoint.vertex_iff, cx, PeriodJoint.unit_coords]; rfl
  exact ⟨h, (PeriodJoint.resolved_uncountable_iff _).mpr ⟨cx u, rfl, h⟩⟩

/-- The two selection criteria agree on *all* unit sections, including those
which do factor through their covers. -/
theorem common_good (u : Groundˣ) : Joint.GoodPoint (surfaceAt u) ↔
    PeriodJoint.GoodPoint (PeriodJoint.genericAt u) := by
  rw [Joint.good_iff, common_cover]
  refine ⟨fun h => ⟨PeriodJoint.extends_unit u, h.2, (PeriodJoint.complexify_iff _ _).mp rfl,
    PeriodJoint.horizontal_of_no_cover _ h.2, (exceptional_at_unit u).2⟩,
    fun h => ⟨surface_extends u, h.2.1⟩⟩

/-- The same integral units give infinitely many good points on both schemes.
Both projections of this particular family are injective. -/
theorem common_sequence :
    Function.Injective (fun n => surfaceAt (PeriodJoint.power n)) ∧
    Function.Injective (fun n => PeriodJoint.genericAt (PeriodJoint.power n)) ∧
    ∀ n, let u := PeriodJoint.power n
         PeriodJoint.value u = 2^(n+1) ∧ Joint.GoodPoint (surfaceAt u) ∧
           PeriodJoint.GoodPoint (PeriodJoint.genericAt u) := by
  exact ⟨Sections.genericPoint_injective, PeriodJoint.sample_injective,
    fun n => ⟨PeriodJoint.sample_value n, Joint.good_generic n,
      (common_good _).mp (Joint.good_generic n)⟩⟩

/-- Even the *paired* period values on the chosen sequence form an infinite set. -/
theorem infinite_joint_values :
    (Set.range (fun n => (Joint.siegel (sx (PeriodJoint.power n)),
      PeriodJoint.siegel (cx (PeriodJoint.power n))))).Infinite := by
  intro h
  apply Joint.infinite_period_values
  exact (h.image Prod.fst).subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩)

section Canonical
open ComplexFibre (D)
open Divisorial CanonicalClass
attribute [local instance] CanonicalClass.rawMod CanonicalClass.commD

/-- The reflexive square, its pullback order on every smooth birational
threefold and a prime attaining the bound on the very map used by `down`. -/
structure CanonicalFacts : Prop where
  closed : IsIntegrallyClosed D
  basis : ∀ x : H, ∃! a : D, a • generator = x
  lc : ∀ {Z : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3),
    Scheme.BirationalOver q (𝟙 (Sp D)) →
    ∀ (z : Z) (hz : Order.coheight z = 1) (K : Type) [Field K]
      [Algebra (Z.Os z) K] [IsFractionRing (Z.Os z) K] (ξ : H),
      IsUnit (Sp.raw (coefficient ξ) (q z)) →
      let v := stalkOrder q h z hz (pullCoeff q h z K ξ)
      v ≠ 0 ∧ (v.log : ℚ) / 2 = logDiscrepancy q h z - 1 ∧ -2 ≤ v.log ∧
        ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℤ) - 2 ≤ v.log
  sharp : ∃ z : Index.Y, ∃ hz : Order.coheight z = 1, z ∈ Index.F.support ∧
    logDiscrepancy Glue.blowdown Index.smooth z = 0 ∧
    ∀ (K : Type) [Field K] [Algebra (Index.Y.Os z) K] [IsFractionRing (Index.Y.Os z) K],
      stalkOrder Glue.blowdown Index.smooth z hz (pullCoeff Glue.blowdown Index.smooth z K generator) =
        WithZero.exp (-2 : ℤ)

theorem canonical_facts : CanonicalFacts :=
  ⟨complex_integrallyClosed, generator_basis, fun q h => log_canonical q h, CanonicalClass.sharp.2.2⟩
end Canonical


/-- The closed fibre calculation used the total quotient ring. Nilpotents
vanish independently by injectivity of restriction to the smooth open. -/
theorem complex_reduced : _root_.IsReduced ComplexFibre.D := by
  have := Index.smooth_U.smooth
  constructor
  intro r hr
  apply (Index.hartogs (Index.j.spCoord 0) (fun z => Index.j.regAt_spCoord 0 z)).unique _ rfl
  rw [map_zero]
  funext z
  have := ((Index.j ≫ πX).smoothAt z).isDomain
  exact isNilpotent_iff_eq_zero.mp ((hr.map Index.j.spCoord).map (Pi.evalRingHom _ z))

/-- Both period maps with one common integral parameter and the precise
normality and discrepancy statements on the geometric quotient. -/
structure Examples : Prop where
  closedSurface : IsClosedImmersion conductor
  closedCone : IsClosedImmersion vertex
  sections : ∀ u, unitSection u ≫ Spec.algebraMap Ground Laurent = 𝟙 _ ∧
    Spec.algebraMap Ground ℚ ≫ unitSection u ≫ conductor = surfaceAt u ∧
    Spec.algebraMap Ground ℚ ≫ unitSection u ≫ vertex = PeriodJoint.genericAt u
  surface : ResolutionFacts Ground sixUnit ∧ ¬ IsIntegrallyClosed (XRing Ground) ∧
    ringKrullDim (XRing Ground) = 3
  surfaceFibres : ∀ (K : Type) [Field K] (i : Ground →+* K),
    IsPullback (Sp.map (Fibre.changeX i)) (pX K) (pX Ground) (Sp.map i) ∧
    IsPullback (Sp.map (Fibre.changeY i)) (π K) (π Ground) (Sp.map (Fibre.changeX i)) ∧
    ringKrullDim (XRing K) = 2 ∧ ¬ IsIntegrallyClosed (XRing K) ∧
    ∃ h : IsUnit (6 : K), ResolutionFacts K h
  cone : Algebra.FiniteType Ground QuotientRing ∧ ringKrullDim QuotientRing = 4 ∧
    (∀ (K : Type) [Field K] [Algebra Ground K], ringKrullDim (K ⊗[Ground] QuotientRing) = 3)
  coneFibre : IsPullback πX base (Spec.algebraMap Ground ℂ) (Spec.algebraMap Ground QuotientRing) ∧
    SmoothN (Glue.blowdown ≫ πX) 3 ∧ IsProper Glue.blowdown ∧ Surjective Glue.blowdown ∧
    Scheme.BirationalOver Glue.blowdown (𝟙 (Sp ComplexFibre.D)) ∧ IsIso (Glue.blowdown ∣_ Glue.away)
  reduced : _root_.IsReduced ComplexFibre.D
  canonical : CanonicalFacts
  surfacePeriod : PeriodMap Fibre.normalize Joint.siegel (sx PeriodJoint.quarterUnit)
  conePeriod : PeriodMap PeriodJoint.down PeriodJoint.siegel (cx PeriodJoint.quarterUnit)
  finiteResolved : ∀ q, {y : Fibre.YAn | Joint.siegel (Fibre.normalize y) = q}.Finite
  exceptional : ∀ u, (cx u).val.support ∈ Glue.vertexIdealX.support ∧
    ¬ {z : PeriodJoint.ZAn | PeriodJoint.siegel (PeriodJoint.down z) =
      PeriodJoint.siegel (cx u)}.Countable
  quarter : PeriodJoint.value PeriodJoint.quarterUnit = 1/4 ∧
    (∃ y, y ≫ π Ground = surfaceAt PeriodJoint.quarterUnit) ∧
    ∃ z, z ≫ quotientProjection = PeriodJoint.genericAt PeriodJoint.quarterUnit
  localLifts : ∀ u, (Horizontal Joint.siegel (sx u) ↔ PeriodJoint.value u ≠ 1/4) ∧
    (Horizontal PeriodJoint.siegel (cx u) ↔ PeriodJoint.value u ≠ 1/4)
  equalValues : ∀ u v, Joint.siegel (sx u) = Joint.siegel (sx v) ↔
    PeriodJoint.siegel (cx u) = PeriodJoint.siegel (cx v)
  good : ∀ u, Joint.GoodPoint (surfaceAt u) ↔ PeriodJoint.GoodPoint (PeriodJoint.genericAt u)
  powers : Function.Injective (fun n => surfaceAt (PeriodJoint.power n)) ∧
    Function.Injective (fun n => PeriodJoint.genericAt (PeriodJoint.power n)) ∧
    ∀ n, let u := PeriodJoint.power n
         PeriodJoint.value u = 2^(n+1) ∧ Joint.GoodPoint (surfaceAt u) ∧
           PeriodJoint.GoodPoint (PeriodJoint.genericAt u)
  points : {p | Joint.GoodPoint p}.Infinite ∧ {p | PeriodJoint.GoodPoint p}.Infinite
  values : (Set.range (fun n => (Joint.siegel (sx (PeriodJoint.power n)),
      PeriodJoint.siegel (cx (PeriodJoint.power n))))).Infinite

/-- Unconditional joint statement. Arithmetic normality of the threefold over
Z[1/6] is separated below from the result over the complex numbers. -/
theorem theorem_7_1 : Examples where
  closedSurface := conductor_closed
  closedCone := vertex_closedImmersion
  sections u := ⟨unit_over u, common_generic u⟩
  surface := ⟨Joint.ground_resolution, Joint.ground_resolution.normalization.nonnormal, Joint.ground_dim⟩
  surfaceFibres := Joint.field_fibre
  cone := ⟨quotient_finiteType, arithmetic_quotient_dim, fun K _ _ => quotient_fibre_dim K⟩
  coneFibre := ⟨PeriodJoint.complex_pullback, Index.smooth, Glue.proper_blowdown,
    Glue.surjective_blowdown, Glue.birational_blowdown, Glue.isIso_away⟩
  reduced := complex_reduced
  canonical := canonical_facts
  surfacePeriod := surface_period
  conePeriod := cone_period
  finiteResolved q := (Joint.finite_siegel q).2
  exceptional := exceptional_at_unit
  quarter := ⟨PeriodJoint.quarter_value, (common_cover _).mpr PeriodJoint.quarter_cover,
    PeriodJoint.quarter_cover⟩
  localLifts := common_lift
  equalValues := same_period_fibres
  good := common_good
  powers := common_sequence
  points := ⟨Joint.infinite_good, PeriodJoint.infinite_good⟩
  values := infinite_joint_values

/-- The extra input for a normal *arithmetic* invariant domain. -/
theorem theorem_7_1_of_normal_cover [IsDomain (Q478.Cone.QuotientModel.Cover parameter)]
    [IsIntegrallyClosed (Q478.Cone.QuotientModel.Cover parameter)] :
    Examples ∧ IsDomain QuotientRing ∧ IsIntegrallyClosed QuotientRing :=
  ⟨theorem_7_1, inferInstance, invariantRing_normal parameter⟩

#print axioms complex_integrallyClosed
#print axioms theorem_7_1
#print axioms theorem_7_1_of_normal_cover
end Q478.TheoremSeven
