import ConeBirational

/-!
# Theorem 7.1, the quotient cone and its period map

The domain is the analytification of the scalar extension of the invariant ring.
The resolving map is the analytification of the proper glued blowdown. The target
is the full genus-three Siegel quotient. Arithmetic sections are compared using
the projection from that same scalar extension.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.PeriodJoint

open AlgebraicGeometry CategoryTheory Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Branch Q478.Twelve.LegendreProduct Q478.Twelve.LegendreProduct.Cone
open ComplexFibre Resolution.ComplexCharts Resolution.ComplexCharts.Glue
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

/-! ## The actual glued morphism -/

/-- The analytic base and the arithmetic model meet in this Cartesian square. -/
theorem complex_pullback : IsPullback πX base (Spec.algebraMap sixthRing ℂ)
    (Spec.algebraMap sixthRing QuotientRing) := Sp.pb_tensor sixthRing ℂ QuotientRing

abbrev ZAn := (blowdown ≫ πX).An (Sp.pt (RingHom.id ℂ))

def down : ZAn → XAn := blowdown.an (π' := πX) rfl

theorem hol_down (z : ZAn) : HolAt down z := blowdown.regAt_an (π' := πX) rfl z

theorem chart_over (i : Resolution.Axis) : attachChart i ≫ blowdown ≫ πX = πY i := by
  rw [← Category.assoc, attach_comm]

def insertChart (i : Resolution.Axis) : YAn i → ZAn := (attachChart i).an (chart_over i)

theorem insert_injective (i : Resolution.Axis) : Function.Injective (insertChart i) :=
  fun _ _ e => Subtype.ext ((attachChart i).pt_injective (congrArg Subtype.val e))

theorem down_insert (i : Resolution.Axis) (y : YAn i) : down (insertChart i y) = contract i y := by
  apply Subtype.ext
  change blowdown.pt ((attachChart i).pt y.val) = (contraction i).pt y.val
  rw [← Scheme.pt.pt_comp, attach_comm]

theorem chart_surjective (z : ZAn) : ∃ i, ∃ y : YAn i, insertChart i y = z := by
  obtain ⟨i, w, hw⟩ := chart_cover z.val.support
  obtain ⟨t, ht⟩ := (Scheme.pt.mem_range_pt_iff (attachChart i) z.val).mpr ⟨w, hw⟩
  refine ⟨i, ⟨t, ?_⟩, Subtype.ext ht⟩
  rw [← chart_over, Scheme.pt.pt_comp, ht]
  exact z.property

theorem down_surjective : Function.Surjective down := by
  intro x
  obtain ⟨i, y, hy⟩ := charts_cover x
  exact ⟨insertChart i y, (down_insert i y).trans hy⟩

/-- Open chart inverses transport a single flag germ to the glued analytic space. -/
theorem glued_flag (z : ZAn) : HasFlagLift (polarized ∘ down) z := by
  obtain ⟨i, y, rfl⟩ := chart_surjective z
  have hi : HolIsoAt (insertChart i) y := (attachChart i).holIsoAt_an (chart_over i) y
  obtain ⟨σ, hs, hl, hr⟩ := hi.exists_inverse
  have e : σ (insertChart i y) = y := hl.eq_of_nhds
  obtain ⟨F, hf, he⟩ := resolved_polarized i y
  refine ⟨F ∘ σ, fun j k => ?_, ?_⟩
  · have h := hf j k
    rw [← e] at h
    exact h.comp (f := σ) hs
  · rw [← e] at he
    filter_upwards [hs.continuousAt.eventually he, hr] with w hw hw'
    change insertChart i (σ w) = w at hw'
    change polarized (contract i (σ w)) = _ at hw
    rw [← down_insert, hw'] at hw
    exact hw

section Siegel
open PolarizedOrbit Q478.Hodge.HodgeGrading

def siegel : XAn → SiegelTarget 3 := orbitHomeomorph 3 ∘ polarized

theorem siegel_coords (x : XAn) : siegel x = coneSiegel (coordEquiv x).val := rfl

theorem continuous_siegel : Continuous siegel :=
  (orbitHomeomorph 3).continuous.comp cone_resolution_polarized.1

theorem finite_siegel (q : SiegelTarget 3) : {x : XAn | siegel x = q}.Finite := by
  obtain ⟨p, rfl⟩ := (orbitHomeomorph 3).surjective q
  simpa only [siegel, Function.comp_apply, (orbitHomeomorph 3).injective.eq_iff]
    using polarized_finite p

variable {T : Type} [TopologicalSpace T] [Plots T]

def SiegelGerm (f : T → SiegelTarget 3) (x : T) : Prop :=
  ∃ Z : T → Siegel 3, (∀ j k, HolAt (fun y => (Z y).val j k) x) ∧
    ∀ᶠ y in 𝓝 x, f y = siegelQuotient (Z y)

theorem germ_flag (f : T → PeriodTarget 3) (x : T) :
    SiegelGerm (orbitHomeomorph 3 ∘ f) x ↔ HasFlagLift f x := by
  constructor
  · rintro ⟨Z, hZ, he⟩
    refine ⟨ofSiegel ∘ Z, fun j k => ?_, ?_⟩
    · simpa only [Function.comp_apply, matrix_ofSiegel] using hZ j k
    filter_upwards [he] with y hy
    apply (orbitHomeomorph 3).injective
    exact hy.trans (congrArg siegelQuotient ((siegelHomeomorph 3).apply_symm_apply (Z y)).symm)
  · rintro ⟨F, hf, he⟩
    exact ⟨siegelHomeomorph 3 ∘ F, hf, he.mono fun _ h => congrArg (orbitHomeomorph 3) h⟩

/-- The same lift works simultaneously for all holomorphic plots through the point. -/
def HorizontalGerm (f : T → SiegelTarget 3) (x : T) : Prop :=
  ∃ Z : T → Siegel 3, (∀ j k, HolAt (fun y => (Z y).val j k) x) ∧
    (∀ᶠ y in 𝓝 x, f y = siegelQuotient (Z y)) ∧
    ∀ (n : ℕ) (p : Cn n → T) (a : Cn n), p a = x → HolAt p a →
      ∀ᶠ b in 𝓝 a, HasSectionsAt (fun c => (grading (ofSiegel (Z (p c)))).step) b ∧
        HorizontalAt (fun c => (grading (ofSiegel (Z (p c)))).step) b ∧
        f (p b) = siegelQuotient (Z (p b))

theorem horizontal_iff (f : T → SiegelTarget 3) (x : T) :
    HorizontalGerm f x ↔ SiegelGerm f x := by
  constructor
  · rintro ⟨Z, hZ, he, _⟩; exact ⟨Z, hZ, he⟩
  rintro ⟨Z, hZ, he⟩
  refine ⟨Z, hZ, he, ?_⟩
  rintro n p a rfl hp
  have h : ∀ᶠ b in 𝓝 a, ∀ j k, AnalyticAt ℂ (fun c => (Z (p c)).val j k) b :=
    eventually_all.mpr fun j => eventually_all.mpr fun k =>
      ((hZ j k).comp (f := p) hp).analyticAt.eventually_analyticAt
  filter_upwards [h, hp.continuousAt.eventually he] with b hb hbe
  obtain ⟨hs, ht⟩ := siegel_horizontal (Z := Z ∘ p) hb
  exact ⟨hs, ht, hbe⟩

theorem glued_horizontal (z : ZAn) : HorizontalGerm (siegel ∘ down) z :=
  (horizontal_iff _ _).mpr ((germ_flag (polarized ∘ down) z).mpr (glued_flag z))

theorem siegel_germ_iff (x : XAn) : SiegelGerm siegel x ↔ x ≠ branchPoint :=
  (germ_flag polarized x).trans (polarized_lift_iff x)

/-- Every point of the vertex contributes an uncountable fibre on the glued resolution. -/
theorem exceptional_uncountable (x : XAn) (hx : (coordEquiv x).val.1.2 = (0,0)) :
    ¬ {z : ZAn | siegel (down z) = siegel x}.Countable := by
  intro h
  apply uncountable_exceptional x hx
  refine (h.preimage (insert_injective .a)).mono ?_
  intro y hy
  change siegel (down (insertChart .a y)) = _
  rw [down_insert, show contract .a y = x from hy]

end Siegel

/-! ## Scheme points, the vertex, and the obstruction on an integral section -/

abbrev Rational := Sp ℚ ⟶ Sp QuotientRing
abbrev Integral := Sp sixthRing ⟶ Sp QuotientRing

def Extends (p : Rational) : Prop :=
  ∃ e : Integral, e ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ ∧
    Spec.algebraMap sixthRing ℚ ≫ e = p

def evalRat (p : Rational) : QuotientRing →+* ℂ := (algebraMap ℚ ℂ).comp (Sp.pre p)

private theorem scalars (p : Rational) (r : sixthRing) :
    evalRat p (algebraMap sixthRing QuotientRing r) = algebraMap ℂ ℂ (algebraMap sixthRing ℂ r) := by
  have := sixth_away
  have e : (evalRat p).comp (algebraMap sixthRing QuotientRing) = algebraMap sixthRing ℂ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ℤ))
    exact RingHom.ext fun z => by simp
  exact DFunLike.congr_fun e r

def complexify (p : Rational) : XAn :=
  pointEquiv.symm (BaseChange.extend (K := ℂ) (R := sixthRing) (evalRat p) (scalars p))

theorem complexify_eval (p : Rational) (r : QuotientRing) :
    pointEquiv (complexify p) (1 ⊗ₜ[sixthRing] r) = evalRat p r := by
  rw [complexify, Equiv.apply_symm_apply, BaseChange.extend_tmul, map_one, one_mul]

theorem complexify_injective : Function.Injective complexify := by
  intro p q e
  have h : Sp.pre p = Sp.pre q := by
    apply RingHom.ext
    intro r
    apply (algebraMap ℚ ℂ).injective
    change evalRat p r = evalRat q r
    rw [← complexify_eval, ← complexify_eval, e]
  rw [← Sp.map_pre p, h, Sp.map_pre]

/-- A point of the complex fibre is the specified rational point after base change
precisely when its morphism commutes with the original arithmetic projection. -/
theorem complexify_iff (x : XAn) (p : Rational) :
    x = complexify p ↔ x.val.hom ≫ base = Spec.algebraMap ℚ ℂ ≫ p := by
  have he : Sp.map (evalRat p) = Spec.algebraMap ℚ ℂ ≫ p := by
    rw [evalRat, Sp.map_comp, Sp.map_pre]; rfl
  have hx : Sp.map (base.pt x.val).toRingHom = x.val.hom ≫ base := Sp.map_pre _
  rw [← he, ← hx]
  constructor
  · rintro rfl
    apply congrArg Sp.map
    rw [base, Sp.map_pt, Sp.toRingHom_pt]
    exact RingHom.ext (complexify_eval p)
  intro h
  have e := congrArg Sp.pre h
  rw [Sp.pre_map, Sp.pre_map, base, Sp.map_pt, Sp.toRingHom_pt] at e
  apply pointEquiv.injective
  apply AlgHom.ext
  intro r
  induction r using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | tmul c a =>
    have ha : pointEquiv x (1 ⊗ₜ[sixthRing] a) = evalRat p a := DFunLike.congr_fun e a
    have hc : c ⊗ₜ[sixthRing] a = c • ((1 : ℂ) ⊗ₜ[sixthRing] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hc, map_smul, map_smul, ha, complexify_eval]

/-- The entire family of vertex sections indexed by units of Z[1/6]. -/
def sectionAt (u : sixthRingˣ) : Integral := Sp.map ((atUnit u).comp vertexMap).toRingHom

def genericAt (u : sixthRingˣ) : Rational := Spec.algebraMap sixthRing ℚ ≫ sectionAt u

theorem extends_unit (u : sixthRingˣ) : Extends (genericAt u) := by
  refine ⟨sectionAt u, ?_, rfl⟩
  change Sp.map _ ≫ Sp.map (algebraMap sixthRing QuotientRing) = _
  have he : ((atUnit u).comp vertexMap).toRingHom.comp (algebraMap sixthRing QuotientRing) =
      RingHom.id sixthRing := RingHom.ext fun x => ((atUnit u).comp vertexMap).commutes x
  rw [← Sp.map_comp, he, Sp.map_id]

def value (u : sixthRingˣ) : ℂ := algebraMap ℚ ℂ (algebraMap sixthRing ℚ (u : sixthRing))

theorem unit_eval (u : sixthRingˣ) (r : QuotientRing) :
    evalRat (genericAt u) r = algebraMap ℚ ℂ (algebraMap sixthRing ℚ (atUnit u (vertexMap r))) := by
  change evalRat (Sp.map (algebraMap sixthRing ℚ) ≫ Sp.map ((atUnit u).comp vertexMap).toRingHom) r = _
  rw [evalRat, ← Sp.map_comp, Sp.pre_map]; rfl

theorem unit_coords (u : sixthRingˣ) : (coordEquiv (complexify (genericAt u))).val = vertex (value u) := by
  have hv (r : QuotientRing) (h : vertexMap r = 0) : evalRat (genericAt u) r = 0 := by
    rw [unit_eval, h, map_zero, map_zero, map_zero]
  rw [coordEquiv_val, coordinates, vertex]
  simp only [Prod.mk.injEq, complexify_eval]
  refine ⟨⟨?_, hv aCoord ?_, hv bCoord ?_⟩, hv cdCoord ?_, hv tcCoord ?_, hv tdCoord ?_⟩
  · rw [unit_eval, vertexMap_s]
    change algebraMap ℚ ℂ (algebraMap sixthRing ℚ
      (LaurentPolynomial.eval₂ (RingHom.id sixthRing) u (LaurentPolynomial.T 1))) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]; rfl
  all_goals
    change (toVertex parameter vertex_denom_unit _).re = 0
    simp [aCoord, bCoord, cdCoord, tcCoord, tdCoord, vertexCoords]

theorem unit_vertex (u : sixthRingˣ) :
    complexify (genericAt u) = includeVertex (vertexParam (value u)) := by
  have h : value u ≠ 0 := ((u.isUnit.map (algebraMap sixthRing ℚ)).map (algebraMap ℚ ℂ)).ne_zero
  apply coordEquiv.injective
  exact Subtype.ext (by rw [unit_coords, vertex_coords, vertexParam_s h])

def quarterUnit : sixthRingˣ := two_unit.unit⁻¹ * two_unit.unit⁻¹

theorem quarter_value : value quarterUnit = 1/4 := by
  have h : 2 * (↑(two_unit.unit⁻¹) : sixthRing) = 1 := two_unit.mul_val_inv
  have hq : 4 * (quarterUnit : sixthRing) = 1 := by
    rw [quarterUnit, Units.val_mul]
    linear_combination (2 * (↑(two_unit.unit⁻¹) : sixthRing) + 1) * h
  have e : 4 * value quarterUnit = 1 := by
    simpa only [value, map_mul, map_ofNat, map_one] using
      congrArg (algebraMap ℚ ℂ) (congrArg (algebraMap sixthRing ℚ) hq)
  linear_combination e / 4

theorem quarter_branch : complexify (genericAt quarterUnit) = branchPoint := by
  rw [unit_vertex, quarter_value]; rfl

theorem rational_germ_iff (p : Rational) :
    SiegelGerm siegel (complexify p) ↔ p ≠ genericAt quarterUnit := by
  rw [siegel_germ_iff, ← quarter_branch, Ne, complexify_injective.eq_iff]

/-- On the very same sections, the arithmetic covering obstruction is quadratic. -/
theorem cover_iff (u : sixthRingˣ) :
    (∃ f, f ≫ quotientProjection = genericAt u) ↔
      ∃ t : ℚ, t * (1 - t) = algebraMap sixthRing ℚ (u : sixthRing) := by
  let g : Laurent →+* ℚ := (algebraMap sixthRing ℚ).comp (atUnit u).toRingHom
  have hg : g parameter = algebraMap sixthRing ℚ (u : sixthRing) := by
    change algebraMap sixthRing ℚ (LaurentPolynomial.eval₂ (RingHom.id sixthRing) u
      (LaurentPolynomial.T 1)) = _
    rw [LaurentPolynomial.eval₂_T, zpow_one]
  have hp : genericAt u = Sp.map (g.comp vertexMap.toRingHom) := by
    rw [Sp.map_comp]
    rw [show g = (algebraMap sixthRing ℚ).comp (atUnit u).toRingHom from rfl, Sp.map_comp,
      Category.assoc, ← Sp.map_comp]; rfl
  rw [hp]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective f
    change Sp.map φ.hom ≫ Sp.map (invariantRing parameter).val.toRingHom = _ at hf
    rw [← Sp.map_comp] at hf
    have he := congrArg Sp.pre hf
    rw [Sp.pre_map, Sp.pre_map] at he
    have hs : φ.hom (algebraMap Laurent (Cover parameter) parameter) = g (vertexMap sCoord) :=
      DFunLike.congr_fun he sCoord
    rw [vertexMap_s, hg, ← (coord_equations parameter).1, map_mul, map_sub, map_one] at hs
    exact ⟨_, hs⟩
  · rintro ⟨t, ht⟩
    let : Algebra Laurent ℚ := g.toAlgebra
    have ht' : t * t = (-parameter) • (1 : ℚ) + (1 : Laurent) • t := by
      rw [← Algebra.algebraMap_eq_smul_one, map_neg, one_smul]
      change t * t = -g parameter + t
      rw [hg, ← ht]; ring
    let w : Vertex parameter →ₐ[Laurent] ℚ := QuadraticAlgebra.lift ⟨t, ht'⟩
    let f := w.comp (toVertex parameter vertex_denom_unit)
    refine ⟨Sp.map f.toRingHom, ?_⟩
    change Sp.map _ ≫ Sp.map (invariantRing parameter).val.toRingHom = _
    rw [← Sp.map_comp]
    apply congrArg Sp.map
    apply RingHom.ext
    intro r
    change w (toVertex parameter vertex_denom_unit r.val) = g (vertexMap r)
    rw [← vertexRestriction_spec]
    exact w.commutes _

theorem quarter_cover : ∃ f, f ≫ quotientProjection = genericAt quarterUnit := by
  apply (cover_iff _).mpr
  refine ⟨1/2, ?_⟩
  apply (algebraMap ℚ ℂ).injective
  change _ = value quarterUnit
  rw [quarter_value]; norm_num

/-- Failure of rational factorization through the double cover implies a horizontal
period germ. At the exceptional rational value 1/4 the two conclusions reverse. -/
theorem horizontal_of_no_cover (p : Rational) (h : ¬ ∃ f, f ≫ quotientProjection = p) :
    HorizontalGerm siegel (complexify p) := by
  rw [horizontal_iff, rational_germ_iff]
  exact fun e => h (e.symm ▸ quarter_cover)

theorem vertex_period (u : sixthRingˣ) : siegel (complexify (genericAt u)) =
    PolarizedOrbit.orbitHomeomorph 3 (PolarizedOrbit.compare 3
      (coarse ![branchJ (value u), legendreJ 3, legendreJ 4])) := by
  have h : value u ≠ 0 := ((u.isUnit.map (algebraMap sixthRing ℚ)).map (algebraMap ℚ ℂ)).ne_zero
  rw [unit_vertex, siegel, Function.comp_apply, polarized, Function.comp_apply, period_vertex,
    vertexParam_s h]

/-! ## The specific sections of §7, in the analytic domain and the full quotient -/

def power (n : ℕ) : sixthRingˣ := (two_unit.pow (n+1)).unit

def sample (n : ℕ) : Rational := genericAt (power n)

theorem sample_eq (n : ℕ) : sample n = Sp.map (rationalPoint n).toRingHom := by
  change Sp.map (algebraMap sixthRing ℚ) ≫ Sp.map (integralPoint n).toRingHom = _
  rw [← Sp.map_comp]; rfl

theorem sample_injective : Function.Injective sample := by
  intro m n e
  rw [sample_eq, sample_eq] at e
  have h := congrArg Sp.pre e
  rw [Sp.pre_map, Sp.pre_map] at h
  exact rationalPoint_injective (AlgHom.ext fun r => DFunLike.congr_fun h r)

theorem sample_no_cover (n : ℕ) : ¬ ∃ f, f ≫ quotientProjection = sample n := by
  rw [sample, cover_iff]
  rintro ⟨t, ht⟩
  rw [power, IsUnit.unit_spec, map_pow, map_ofNat] at ht
  have hp : (1 : ℚ) < 2 ^ (n+1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  nlinarith [sq_nonneg (2*t-1)]

theorem sample_value (n : ℕ) : value (power n) = 2^(n+1) := by
  rw [value, power, IsUnit.unit_spec, map_pow, map_ofNat, map_pow, map_ofNat]

theorem sample_generic (n : ℕ) (r : QuotientRing) :
    pointEquiv (complexify (sample n)) (1 ⊗ₜ[sixthRing] r) =
      algebraMap ℚ ℂ (genericPoint n (1 ⊗ₜ[sixthRing] r)) := by
  rw [complexify_eval, sample_eq, evalRat, Sp.pre_map, genericPoint_tmul, one_mul]; rfl

/-- All clauses refer to the same morphism. The last fibre is on the glued space. -/
def GoodPoint (p : Rational) : Prop :=
  Extends p ∧ (¬ ∃ f, f ≫ quotientProjection = p) ∧
  (complexify p).val.hom ≫ base = Spec.algebraMap ℚ ℂ ≫ p ∧
  HorizontalGerm siegel (complexify p) ∧
  ¬ {z : ZAn | siegel (down z) = siegel (complexify p)}.Countable

theorem good_sample (n : ℕ) : GoodPoint (sample n) := by
  refine ⟨extends_unit _, sample_no_cover n, (complexify_iff _ _).mp rfl,
    horizontal_of_no_cover _ (sample_no_cover n), exceptional_uncountable _ ?_⟩
  rw [sample, unit_coords]; rfl

theorem infinite_good : {p | GoodPoint p}.Infinite :=
  (Set.infinite_range_of_injective sample_injective).mono (by rintro _ ⟨n, rfl⟩; exact good_sample n)

theorem infinite_good_values : ((siegel ∘ complexify) '' {p | GoodPoint p}).Infinite := by
  intro hf
  have h := hf.biUnion (t := fun q => {x : XAn | siegel x = q}) fun q _ => finite_siegel q
  apply infinite_good.image complexify_injective.injOn
  refine h.subset ?_
  rintro _ ⟨p, hp, rfl⟩
  exact Set.mem_biUnion ⟨p, hp, rfl⟩ rfl

/-! ## Exact change of fibres under proper resolution -/

/-- The axes tested by the scheme-theoretic vertex ideal are the two invariant
coordinates on this analytification. -/
theorem vertex_iff (x : XAn) : x.val.support ∈ vertexIdealX.support ↔
    (coordEquiv x).val.1.2 = (0,0) := by
  have h (i : Resolution.Axis) : (base.pt x.val).toRingHom (Resolution.axis i) =
      pointEquiv x (1 ⊗ₜ[sixthRing] Resolution.axis i) := by
    rw [base, Sp.map_pt, Sp.toRingHom_pt]; rfl
  have haway : x.val.support ∈ away ↔
      ∃ i, IsUnit ((base.pt x.val).toRingHom (Resolution.axis i)) := mem_away_iff x.val
  constructor
  · intro hv
    have he (i : Resolution.Axis) : pointEquiv x (1 ⊗ₜ[sixthRing] Resolution.axis i) = 0 := by
      by_contra hn
      exact haway.mpr ⟨i, by rw [h]; exact isUnit_iff_ne_zero.mpr hn⟩ hv
    exact Prod.ext (he .a) (he .b)
  · intro he
    by_contra ha
    obtain ⟨i, hi⟩ := haway.mp ha
    rw [h] at hi
    cases i
    · exact hi.ne_zero (congrArg Prod.fst he)
    · exact hi.ne_zero (congrArg Prod.snd he)

theorem away_subsingleton (x : XAn) (hx : x.val.support ∈ away) :
    {z : ZAn | down z = x}.Subsingleton := by
  have := isIso_away
  intro z hz w hw
  apply Subtype.ext
  have sq := isPullback_morphismRestrict blowdown away
  let t := x.val.restrict away hx
  have ht : away.ι.pt t = x.val := x.val.pt_restrict away hx
  have ez : away.ι.pt t = blowdown.pt z.val := ht.trans (congrArg Subtype.val (Eq.symm hz))
  have ew : away.ι.pt t = blowdown.pt w.val := ht.trans (congrArg Subtype.val (Eq.symm hw))
  have he : sq.ptLift t z.val ez = sq.ptLift t w.val ew := (blowdown ∣_ away).pt_injective
    ((sq.ptLift_fst ..).trans (sq.ptLift_fst ..).symm)
  exact (sq.ptLift_snd t z.val ez).symm.trans ((congrArg (blowdown ⁻¹ᵁ away).ι.pt he).trans
    (sq.ptLift_snd ..))

/-- A period fibre on the resolution is finite exactly when the original period
fibre misses the vertex. The test must run over the entire original fibre. -/
theorem resolved_finite_iff (q : PolarizedOrbit.SiegelTarget 3) :
    {z : ZAn | siegel (down z) = q}.Finite ↔ ∀ x, siegel x = q → x.val.support ∈ away := by
  constructor
  · rintro hf x rfl
    by_contra hx
    exact exceptional_uncountable x ((vertex_iff x).mp (not_not.mp hx)) hf.countable
  intro h
  have hf := (finite_siegel q).biUnion (t := fun x => {z : ZAn | down z = x})
    fun x hx => (away_subsingleton x (h x hx)).finite
  exact hf.subset fun z hz => Set.mem_biUnion (show down z ∈ {x | siegel x = q} from hz) rfl

/-- In particular there are no countably infinite fibres of the resolved map. -/
theorem resolved_uncountable_iff (q : PolarizedOrbit.SiegelTarget 3) :
    (¬ {z : ZAn | siegel (down z) = q}.Countable) ↔
      ∃ x : XAn, siegel x = q ∧ x.val.support ∈ vertexIdealX.support := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply Set.Finite.countable
    exact (resolved_finite_iff q).mpr fun x hx hv => hn ⟨x, hx, hv⟩
  rintro ⟨x, rfl, hx⟩
  exact exceptional_uncountable x ((vertex_iff x).mp hx)

theorem no_local_section :
    ¬ ∃ σ : XAn → ZAn, HolAt σ branchPoint ∧ down ∘ σ =ᶠ[𝓝 branchPoint] id := by
  rintro ⟨σ, hs, he⟩
  apply no_polarized_branch_lift
  obtain ⟨F, hf, h⟩ := glued_flag (σ branchPoint)
  refine ⟨F ∘ σ, fun j k => (hf j k).comp (f := σ) hs, ?_⟩
  filter_upwards [hs.continuousAt.eventually h, he] with x hx e
  change polarized (down (σ x)) = _ at hx
  rw [show down (σ x) = x from e] at hx
  exact hx

/-- Every integral section in the sequence has the advertised generic fibre, whose
complexification actually lies over the scheme-theoretic vertex of the blowdown. -/
theorem section_comparison (n : ℕ) :
    integralSection n ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ ∧
    Spec.algebraMap sixthRing ℚ ≫ integralSection n = sample n ∧
    (complexify (sample n)).val.hom ≫ base = Spec.algebraMap ℚ ℂ ≫ sample n ∧
    (complexify (sample n)).val.support ∈ vertexIdealX.support ∧
    siegel (complexify (sample n)) = PolarizedOrbit.orbitHomeomorph 3
      (PolarizedOrbit.compare 3 (coarse ![branchJ (2^(n+1)), legendreJ 3, legendreJ 4])) := by
  refine ⟨integralSection_over_base n, rfl, (complexify_iff _ _).mp rfl, ?_, ?_⟩
  · rw [vertex_iff, sample, unit_coords]; rfl
  · rw [sample, vertex_period, sample_value]

theorem infinite_integral_sections :
    {e : Integral | e ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ ∧
      GoodPoint (Spec.algebraMap sixthRing ℚ ≫ e)}.Infinite := by
  have h : Function.Injective integralSection := by
    intro i j e
    apply sample_injective
    rw [← (section_comparison i).2.1, ← (section_comparison j).2.1, e]
  refine (Set.infinite_range_of_injective h).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨integralSection_over_base n, good_sample n⟩

/-- The period and arithmetic part of Theorem 7.1 on the explicit affine quotient.
Neither a normality hypothesis nor a discrepancy computation enters this statement. -/
theorem theorem_7_1_cone_period :
    Algebra.FiniteType sixthRing QuotientRing ∧ ringKrullDim QuotientRing = 4 ∧
    (∀ (K : Type) [Field K] [Algebra sixthRing K], ringKrullDim (K ⊗[sixthRing] QuotientRing) = 3) ∧
    IsPullback πX base (Spec.algebraMap sixthRing ℂ) (Spec.algebraMap sixthRing QuotientRing) ∧
    SmoothN (blowdown ≫ πX) 3 ∧ IsProper blowdown ∧ Surjective blowdown ∧
    Scheme.BirationalOver blowdown (𝟙 (Sp D)) ∧ IsIso (blowdown ∣_ away) ∧
    Function.Surjective down ∧ (∀ z, HolAt down z) ∧
    Continuous siegel ∧ (∀ q, {x : XAn | siegel x = q}.Finite) ∧
    (∀ z : ZAn, HorizontalGerm (siegel ∘ down) z) ∧
    (∀ q, {z : ZAn | siegel (down z) = q}.Finite ↔ ∀ x, siegel x = q → x.val.support ∈ away) ∧
    (∀ x : XAn, SiegelGerm siegel x ↔ x ≠ branchPoint) ∧
    Extends (genericAt quarterUnit) ∧ complexify (genericAt quarterUnit) = branchPoint ∧
    ¬ SiegelGerm siegel (complexify (genericAt quarterUnit)) ∧
    {e : Integral | e ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ ∧
      GoodPoint (Spec.algebraMap sixthRing ℚ ≫ e)}.Infinite ∧
    {p | GoodPoint p}.Infinite ∧ ((siegel ∘ complexify) '' {p | GoodPoint p}).Infinite := by
  refine ⟨quotient_finiteType, arithmetic_quotient_dim, fun K _ _ => quotient_fibre_dim K,
    complex_pullback, smooth_glued smoothN_πY, proper_blowdown, surjective_blowdown, birational_blowdown,
    isIso_away, down_surjective, hol_down, continuous_siegel, finite_siegel, glued_horizontal,
    resolved_finite_iff, siegel_germ_iff, extends_unit _, quarter_branch, ?_,
    infinite_integral_sections, infinite_good, infinite_good_values⟩
  rw [rational_germ_iff]; exact fun h => h rfl

/-- Separate normality input for the complex fibre from the unconditional period theorem. -/
theorem complex_normal_of_cover [IsDomain (Cover (fibreParameter ℂ))]
    [IsIntegrallyClosed (Cover (fibreParameter ℂ))] : IsIntegrallyClosed D :=
  quotient_fibre_normal ℂ

#print axioms theorem_7_1_cone_period
#print axioms section_comparison
#print axioms resolved_uncountable_iff
#print axioms complexify_iff
#print axioms cover_iff
#print axioms no_local_section
#print axioms complex_normal_of_cover

end Q478.Cone.QuotientModel.PeriodJoint
