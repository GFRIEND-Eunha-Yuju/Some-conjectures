import Q478.ConeAction
import Q478.BranchIntegral

/-!
# The vertex in the affine quotient of §7

Work over a coefficient ring `L` with parameter `s`, eventually `L = R[s,s⁻¹]`.
The relation `t(1-t) = s` makes both `t` and `t-1` units when `s` is a unit.
A single extra coordinate inverts the product of the other four denominators.
We restrict the actual invariant subring to the vertex by first evaluating in
`L[ω]/(ω²-ω+s)`. Conjugation fixes precisely the scalar part of this algebra.

The affine quotient is of finite type, and the cover is finite and surjective.
The closed vertex curve gives integral sections with distinct rational generic
fibres. None of these rational points lifts to the cover over `ℚ`.
-/

noncomputable section

namespace Q478.Cone.QuotientModel

open MvPolynomial

inductive Coord where
  | t | a | b | c | d | w
  deriving DecidableEq

instance : Finite Coord := by
  apply Set.finite_univ_iff.mp
  refine (Set.toFinite ({.a, .b, .c, .d, .t, .w} : Set Coord)).subset ?_
  intro i _
  cases i <;> simp

variable {L : Type*} [CommRing L] (s : L)

/-- The product to be inverted besides `s`. -/
def denom (a b : L) : L :=
  (a ^ 2 + 3) * (a ^ 2 + 3 - 1) * (b ^ 2 + 4) * (b ^ 2 + 4 - 1)

def equations (x : Coord → L) : Prop :=
  x .t * (1 - x .t) = s ∧
  x .c ^ 2 = x .a ^ 2 + x .b ^ 2 ∧
  x .d ^ 2 = x .a ^ 2 + 2 * x .b ^ 2 ∧
  denom (x .a) (x .b) * x .w = 1

def relations : Ideal (MvPolynomial Coord L) :=
  Ideal.span {X .t * (1 - X .t) - C s,
    X .c ^ 2 - (X .a ^ 2 + X .b ^ 2),
    X .d ^ 2 - (X .a ^ 2 + 2 * X .b ^ 2),
    denom (X .a) (X .b) * X .w - 1}

/-- Coordinate ring of the open cone times the punctured `t`-line for Laurent `s`. -/
abbrev Cover := MvPolynomial Coord L ⧸ relations s

def coord (i : Coord) : Cover s := Ideal.Quotient.mkₐ L (relations s) (X i)

variable {B : Type*} [CommRing B] [Algebra L B]

private theorem kills_relations_iff (f : MvPolynomial Coord L →ₐ[L] B) :
    relations s ≤ RingHom.ker f ↔ equations (algebraMap L B s) (fun i ↦ f (X i)) := by
  simp only [relations, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff,
    SetLike.mem_coe, RingHom.mem_ker, equations, denom, map_sub, map_mul, map_add, map_pow,
    map_one, map_ofNat, algHom_C, sub_eq_zero]

theorem coord_equations : equations (algebraMap L (Cover s) s) (coord s) := by
  apply (kills_relations_iff s (Ideal.Quotient.mkₐ L (relations s))).mp
  exact (Ideal.Quotient.mkₐ_ker L (relations s)).symm.le

/-- Evaluate on a solution in an arbitrary commutative `L`-algebra. -/
def atSolution (x : Coord → B) (hx : equations (algebraMap L B s) x) : Cover s →ₐ[L] B :=
  Ideal.Quotient.liftₐ (relations s) (aeval x) (by
    have h := (kills_relations_iff s (aeval x)).mpr (by simpa only [aeval_X] using hx)
    exact fun _ ha ↦ h ha)

@[simp] theorem atSolution_coord (x : Coord → B) (hx : equations (algebraMap L B s) x)
    (i : Coord) : atSolution s x hx (coord s i) = x i := by
  change (aeval x : MvPolynomial Coord L →ₐ[L] B) (X i) = x i
  exact aeval_X x i

theorem cover_ext {f g : Cover s →ₐ[L] B} (h : ∀ i, f (coord s i) = g (coord s i)) :
    f = g :=
  Ideal.Quotient.algHom_ext L (MvPolynomial.algHom_ext h)

/-- Point functor of the presentation, including algebras with zero divisors. -/
def solutionsEquiv : (Cover s →ₐ[L] B) ≃ {x : Coord → B // equations (algebraMap L B s) x} where
  toFun f := ⟨fun i ↦ f (coord s i), by
    obtain ⟨ht, hc, hd, hw⟩ := coord_equations s
    unfold equations
    simpa only [denom, map_mul, map_add, map_pow, map_sub, map_ofNat, map_one,
      AlgHom.commutes] using And.intro (congrArg f ht)
        (And.intro (congrArg f hc) (And.intro (congrArg f hd) (congrArg f hw)))⟩
  invFun x := atSolution s x.val x.property
  left_inv f := cover_ext s fun i ↦ atSolution_coord _ _ _ i
  right_inv x := Subtype.ext (funext fun i ↦ atSolution_coord _ _ _ i)

/-- The action on coordinates, including the unchanged inverse denominator. -/
def flipCoords (x : Coord → L) : Coord → L
  | .t => 1 - x .t
  | .c => -x .c
  | .d => -x .d
  | i => x i

theorem equations_flip {x : Coord → L} (hx : equations s x) : equations s (flipCoords x) := by
  refine ⟨?_, ?_, ?_, hx.2.2.2⟩
  · simpa only [flipCoords, sub_sub_cancel, mul_comm] using hx.1
  · simpa only [flipCoords, neg_sq] using hx.2.1
  · simpa only [flipCoords, neg_sq] using hx.2.2.1

section FieldPoints

variable {K : Type*} [Field K]

/-- Add the auxiliary inverse coordinate to a tuple from `ConeAction`. -/
def withInverse (p : K × K × K × K × K) (w : K) : Coord → K
  | .t => p.1
  | .a => p.2.1
  | .b => p.2.2.1
  | .c => p.2.2.2.1
  | .d => p.2.2.2.2
  | .w => w

theorem flipCoords_withInverse (p : K × K × K × K × K) (w : K) :
    flipCoords (withInverse p w) = withInverse (reflectPoint p) w := by
  funext i
  cases i <;> rfl

/-- For each nonzero parameter the solutions project bijectively onto the
corresponding fibre of `coneOpen`. The inverse coordinate adds no choices. -/
theorem coneOpen_iff {r : K} (hr : r ≠ 0) (p : K × K × K × K × K) :
    coneOpen p ∧ (coneParams p).1 = r ↔ ∃! w, equations r (withInverse p w) := by
  rcases p with ⟨t, a, b, c, d⟩
  have hD' : IsUnit (denom a b) ↔ a ^ 2 + 3 ≠ 0 ∧ a ^ 2 + 3 ≠ 1 ∧
      b ^ 2 + 4 ≠ 0 ∧ b ^ 2 + 4 ≠ 1 := by
    simp only [denom, isUnit_iff_ne_zero, mul_ne_zero_iff, sub_ne_zero, and_assoc]
  constructor
  · rintro ⟨⟨⟨hc, hd⟩, _, h⟩, ht⟩
    obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp (hD'.mpr h)
    exact ⟨w, ⟨ht, hc, hd, hw⟩, fun v hv ↦
      left_inv_eq_right_inv ((mul_comm v (denom a b)).trans hv.2.2.2) hw⟩
  · rintro ⟨w, ⟨ht, hc, hd, hw⟩, _⟩
    exact ⟨⟨⟨hc, hd⟩, ne_of_eq_of_ne ht hr, hD'.mp (isUnit_iff_exists_inv.mpr ⟨w, hw⟩)⟩, ht⟩

end FieldPoints

def reflection : Cover s →ₐ[L] Cover s :=
  atSolution s _ (equations_flip _ (coord_equations s))

@[simp] theorem reflection_coord (i : Coord) :
    reflection s (coord s i) = flipCoords (coord s) i := atSolution_coord _ _ _ _

theorem reflection_sq : (reflection s).comp (reflection s) = AlgHom.id L (Cover s) := by
  apply cover_ext
  intro i
  cases i <;> simp [flipCoords]

/-- The coordinate ring of the affine quotient, defined by all invariant functions. -/
def invariantRing : Subalgebra L (Cover s) :=
  AlgHom.equalizer (reflection s) (AlgHom.id L (Cover s))

theorem cover_finiteType : Algebra.FiniteType L (Cover s) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ L (relations s))
    (Ideal.Quotient.mkₐ_surjective _ _)

open Polynomial in
/-- The orbit polynomial of `x` is monic of degree two over the fixed ring. -/
theorem cover_integral : Algebra.IsIntegral (invariantRing s) (Cover s) := by
  constructor
  intro x
  have hσ : reflection s (reflection s x) = x := AlgHom.congr_fun (reflection_sq s) x
  let u : invariantRing s := ⟨x + reflection s x, by
    change reflection s (x + reflection s x) = x + reflection s x
    rw [map_add, hσ, add_comm]⟩
  let v : invariantRing s := ⟨x * reflection s x, by
    change reflection s (x * reflection s x) = x * reflection s x
    rw [map_mul, hσ, mul_comm]⟩
  refine ⟨Polynomial.X ^ 2 - (Polynomial.C u * Polynomial.X - Polynomial.C v),
    monic_X_pow_sub ?_, ?_⟩
  · refine (degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (degree_C_mul_X_le _).trans_lt (by norm_num)
    · exact degree_C_le.trans_lt (by norm_num)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change x ^ 2 - ((x + reflection s x) * x - x * reflection s x) = 0
    ring

theorem cover_finite : Module.Finite (invariantRing s) (Cover s) := by
  have := cover_finiteType s
  exact Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨cover_integral s, Algebra.FiniteType.of_restrictScalars_finiteType L _ _⟩

open QuadraticAlgebra

/-- Before taking invariants the vertex is the quadratic algebra with `ω² = ω - s`. -/
abbrev Vertex := QuadraticAlgebra L (-s) 1

variable (hD : IsUnit (denom (0 : L) 0))

def vertexCoords : Coord → Vertex s
  | .t => ω
  | .w => algebraMap L (Vertex s) ↑hD.unit⁻¹
  | _ => 0

theorem vertex_equations : equations (algebraMap L (Vertex s) s) (vertexCoords s hD) := by
  refine ⟨?_, by simp [vertexCoords], by simp [vertexCoords], ?_⟩
  · change (ω : Vertex s) * (1 - ω) = algebraMap L (Vertex s) s
    rw [mul_sub, mul_one, omega_mul_omega_eq_algebraMap, map_neg, map_one, one_mul]
    ring
  · simpa only [denom, vertexCoords, map_mul, map_add, map_pow, map_zero, map_sub, map_ofNat,
      map_one] using congrArg (algebraMap L (Vertex s)) hD.mul_val_inv

def toVertex : Cover s →ₐ[L] Vertex s := atSolution s _ (vertex_equations s hD)

@[simp] theorem toVertex_coord (i : Coord) :
    toVertex s hD (coord s i) = vertexCoords s hD i := atSolution_coord _ _ _ _

theorem toVertex_surjective : Function.Surjective (toVertex s hD) := by
  intro z
  refine ⟨z.re • (1 : Cover s) + z.im • coord s .t, ?_⟩
  rw [map_add, map_smul, map_smul, map_one, toVertex_coord]
  exact re_smul_add_im_smul z

/-- The quadratic algebra represents exactly the vertex subscheme, including
its points with values in nonreduced algebras. -/
theorem factors_through_vertex_iff (f : Cover s →ₐ[L] B) :
    (∃! g : Vertex s →ₐ[L] B, g.comp (toVertex s hD) = f) ↔
      f (coord s .a) = 0 ∧ f (coord s .b) = 0 ∧
      f (coord s .c) = 0 ∧ f (coord s .d) = 0 := by
  constructor
  · rintro ⟨g, rfl, _⟩
    simp [vertexCoords]
  · rintro ⟨ha, hb, hc, hd⟩
    have ht := ((solutionsEquiv s) f).property.1
    change f (coord s .t) * (1 - f (coord s .t)) = algebraMap L B s at ht
    have hω : f (coord s .t) * f (coord s .t) = (-s) • (1 : B) + (1 : L) • f (coord s .t) := by
      rw [← Algebra.algebraMap_eq_smul_one, map_neg, one_smul, ← ht]
      ring
    let g : Vertex s →ₐ[L] B := QuadraticAlgebra.lift ⟨_, hω⟩
    have hg : g ω = f (coord s .t) := by simp [g]
    have hw : algebraMap L B ↑hD.unit⁻¹ = f (coord s .w) := by
      have hw' := congrArg f (coord_equations s).2.2.2
      have hu := congrArg (algebraMap L B) hD.mul_val_inv
      simp only [denom, map_mul, map_add, map_pow, map_ofNat, map_one, map_zero, map_sub,
        ha, hb] at hw' hu
      exact left_inv_eq_right_inv ((mul_comm _ _).trans hu) hw'
    have hcomp : g.comp (toVertex s hD) = f := by
      apply cover_ext
      intro i
      cases i <;> simp [vertexCoords, hg, ha, hb, hc, hd, hw]
    refine ⟨g, hcomp, ?_⟩
    intro g' hg'
    apply AlgHom.ext
    intro z
    obtain ⟨x, rfl⟩ := toVertex_surjective s hD z
    exact AlgHom.congr_fun (hg'.trans hcomp.symm) x

/-- Quadratic conjugation, regarded as an algebra endomorphism over the base. -/
def conjugation : Vertex s →ₐ[L] Vertex s where
  toFun := star
  map_one' := by simp
  map_zero' := by simp
  map_add' := star_add
  map_mul' x y := by rw [star_mul, mul_comm]
  commutes' r := by apply QuadraticAlgebra.ext <;> simp

theorem vertex_equivariant :
    (toVertex s hD).comp (reflection s) = (conjugation s).comp (toVertex s hD) := by
  apply cover_ext
  intro i
  cases i <;> simp [flipCoords, vertexCoords]
  change 1 - (ω : Vertex s) = star ω
  apply QuadraticAlgebra.ext <;> simp

/-- Conjugation sends `u + vω` to `u + v - vω`. Comparing constant coefficients
forces `v = 0` without any reducedness or characteristic assumption. -/
theorem invariant_im_zero (x : invariantRing s) : (toVertex s hD x.val).im = 0 := by
  have hx : reflection s x.val = x.val := x.property
  have he := AlgHom.congr_fun (vertex_equivariant s hD) x.val
  change toVertex s hD (reflection s x.val) = star (toVertex s hD x.val) at he
  rw [hx] at he
  have hh := congrArg QuadraticAlgebra.re he.symm
  rw [re_star, one_mul] at hh
  exact add_left_cancel (hh.trans (add_zero _).symm)

/-- The restriction of invariant functions to the vertex, with values in `L` itself. -/
def vertexRestriction : invariantRing s →ₐ[L] L where
  toFun x := (toVertex s hD x.val).re
  map_one' := by change (toVertex s hD 1).re = 1; rw [map_one, re_one]
  map_zero' := by change (toVertex s hD 0).re = 0; rw [map_zero, re_zero]
  map_add' x y := by
    change (toVertex s hD (x.val + y.val)).re = _
    rw [map_add, re_add]
  map_mul' x y := by
    change (toVertex s hD (x.val * y.val)).re = _
    rw [map_mul, re_mul, invariant_im_zero s hD x, mul_zero, zero_mul, add_zero]
  commutes' r := by
    change (toVertex s hD (algebraMap L (Cover s) r)).re = r
    rw [AlgHom.commutes, algebraMap_re]

theorem vertexRestriction_spec (x : invariantRing s) :
    algebraMap L (Vertex s) (vertexRestriction s hD x) = toVertex s hD x.val := by
  apply QuadraticAlgebra.ext
  · rfl
  · exact (invariant_im_zero s hD x).symm

theorem vertexRestriction_surjective : Function.Surjective (vertexRestriction s hD) :=
  fun r ↦ ⟨algebraMap L (invariantRing s) r, (vertexRestriction s hD).commutes r⟩

include hD in
/-- The involution on the coordinate ring already acts nontrivially at the vertex. -/
theorem reflection_ne_id [Nontrivial L] : reflection s ≠ AlgHom.id L (Cover s) := by
  intro e
  have he := (reflection_coord s .t).symm.trans (AlgHom.congr_fun e (coord s .t))
  have hh := congrArg (fun x ↦ (toVertex s hD x).re) he
  simp [flipCoords, vertexCoords] at hh

section Arithmetic

open Q478.Branch

/-- The base ring of the parameter `s` over `ℤ[1/6]`. -/
abbrev Laurent := LaurentPolynomial sixthRing

def parameter : Laurent := LaurentPolynomial.T 1

theorem parameter_unit : IsUnit parameter := LaurentPolynomial.isUnit_T 1

theorem vertex_denom_unit : IsUnit (denom (0 : Laurent) 0) := by
  obtain ⟨h₃, h₂, h₄, h₃'⟩ := vertex_constants
  have h : IsUnit (denom (0 : sixthRing) 0) := by
    simpa [denom] using (((h₃.mul h₂).mul h₄).mul h₃')
  simpa only [denom, map_mul, map_add, map_pow, map_zero, map_sub, map_ofNat, map_one]
    using h.map (algebraMap sixthRing Laurent)

/-- Coordinate ring of the threefold quotient over `ℤ[1/6]`. -/
abbrev QuotientRing := ↥(invariantRing parameter)

/-- Artin–Tate for `ℤ[1/6] ⊆ QuotientRing ⊆ Cover parameter`. -/
theorem quotient_finiteType : Algebra.FiniteType sixthRing QuotientRing := by
  have : IsNoetherianRing sixthRing := is_noetherian_subring_closure _ (Set.finite_singleton _)
  have hft : Algebra.FiniteType sixthRing (Cover parameter) :=
    Algebra.FiniteType.trans (inferInstanceAs (Algebra.FiniteType sixthRing Laurent))
      (cover_finiteType parameter)
  have : IsScalarTower sixthRing QuotientRing (Cover parameter) :=
    IsScalarTower.of_algebraMap_eq (R := sixthRing) (S := QuotientRing)
      (A := Cover parameter) fun _ ↦ rfl
  exact ⟨fg_of_fg_of_fg sixthRing QuotientRing (Cover parameter) hft.1 (cover_finite parameter).1
    Subtype.val_injective⟩

def sCoord : QuotientRing := algebraMap Laurent QuotientRing parameter

/-- The ring map of the closed vertex curve `Gₘ → Spec QuotientRing`. -/
def vertexMap : QuotientRing →ₐ[sixthRing] Laurent :=
  (vertexRestriction parameter vertex_denom_unit).restrictScalars sixthRing

theorem vertexMap_surjective : Function.Surjective vertexMap :=
  vertexRestriction_surjective parameter vertex_denom_unit

open AlgebraicGeometry in
/-- The actual closed immersion from the spectrum of `ℤ[1/6][s,s⁻¹]`. -/
theorem vertex_closedImmersion :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom vertexMap.toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ vertexMap_surjective

@[simp] theorem vertexMap_s : vertexMap sCoord = parameter :=
  (vertexRestriction parameter vertex_denom_unit).commutes parameter

/-- Evaluation on `Gₘ`, including the negative powers. -/
def atUnit (u : sixthRingˣ) : Laurent →ₐ[sixthRing] sixthRing where
  __ := LaurentPolynomial.eval₂ (RingHom.id sixthRing) u
  commutes' r := LaurentPolynomial.eval₂_C (RingHom.id sixthRing) u r

/-- Each of these maps is defined on every invariant function of the open cone. -/
def integralPoint (n : ℕ) : QuotientRing →ₐ[sixthRing] sixthRing :=
  (atUnit (two_unit.pow (n + 1)).unit).comp vertexMap

@[simp] theorem integralPoint_s (n : ℕ) : integralPoint n sCoord = 2 ^ (n + 1) := by
  rw [integralPoint, AlgHom.comp_apply, vertexMap_s]
  change LaurentPolynomial.eval₂ (RingHom.id sixthRing) (two_unit.pow (n + 1)).unit
    (LaurentPolynomial.T 1) = _
  rw [LaurentPolynomial.eval₂_T, zpow_one, IsUnit.unit_spec]

/-- Generic fibre of the integral point. -/
def rationalPoint (n : ℕ) : QuotientRing →ₐ[sixthRing] ℚ :=
  (Algebra.ofId sixthRing ℚ).comp (integralPoint n)

@[simp] theorem rationalPoint_s (n : ℕ) : rationalPoint n sCoord = 2 ^ (n + 1) := by
  rw [rationalPoint, AlgHom.comp_apply, integralPoint_s, map_pow, map_ofNat]

theorem rationalPoint_injective : Function.Injective rationalPoint := by
  intro m n e
  have h := AlgHom.congr_fun e sCoord
  rw [rationalPoint_s, rationalPoint_s] at h
  exact Nat.add_right_cancel ((pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2)).injective h)

theorem integralPoint_injective : Function.Injective integralPoint := by
  intro m n e
  apply rationalPoint_injective
  rw [rationalPoint, rationalPoint, e]

set_option synthInstance.maxHeartbeats 220000 in
/-- A rational point of the cover extending this point would give a rational
solution of `t(1-t) = 2^(n+1)`, impossible even over the reals. -/
theorem no_rational_lift (n : ℕ) :
    ¬ ∃ f : Cover parameter →+* ℚ, ∀ x : QuotientRing, f x.val = rationalPoint n x := by
  rintro ⟨f, hf⟩
  have hs := (hf sCoord).trans (rationalPoint_s n)
  change f (algebraMap Laurent (Cover parameter) parameter) = _ at hs
  rw [← (coord_equations parameter).1, map_mul, map_sub, map_one] at hs
  have hp : (1 : ℚ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  nlinarith [sq_nonneg (2 * f (coord parameter .t) - 1)]

/-- Infinitely many distinct rational points extend over `ℤ[1/6]` and have no
rational lift to the open cone. -/
theorem infinite_integral_generic_fibres :
    {p : QuotientRing →ₐ[sixthRing] ℚ |
      (∃ q : QuotientRing →ₐ[sixthRing] sixthRing, (Algebra.ofId sixthRing ℚ).comp q = p) ∧
      ¬ ∃ f : Cover parameter →+* ℚ, ∀ x : QuotientRing, f x.val = p x}.Infinite := by
  refine (Set.infinite_range_of_injective rationalPoint_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨⟨integralPoint n, rfl⟩, no_rational_lift n⟩

open AlgebraicGeometry CategoryTheory

/-- The morphism to the quotient, induced by inclusion of the fixed subring. -/
def quotientProjection :
    Spec (CommRingCat.of (Cover parameter)) ⟶ Spec (CommRingCat.of QuotientRing) :=
  Spec.map (CommRingCat.ofHom (invariantRing parameter).val.toRingHom)

theorem quotientProjection_finite : IsFinite quotientProjection := by
  apply (IsFinite.SpecMap_iff _).mpr
  exact cover_finite parameter

theorem quotientProjection_surjective : Surjective quotientProjection := by
  have h : (algebraMap QuotientRing (Cover parameter)).IsIntegral :=
    algebraMap_isIntegral_iff.mpr (cover_integral parameter)
  exact ⟨h.comap_surjective Subtype.val_injective⟩

/-- The integral points as sections over the actual base. -/
def integralSection (n : ℕ) :
    Spec (CommRingCat.of sixthRing) ⟶ Spec (CommRingCat.of QuotientRing) :=
  Spec.map (CommRingCat.ofHom (integralPoint n).toRingHom)

theorem integralSection_over_base (n : ℕ) :
    integralSection n ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ := by
  unfold integralSection Spec.algebraMap
  rw [← Spec.map_comp, Spec.map_eq_id]
  apply CommRingCat.hom_ext
  exact RingHom.ext fun x ↦ (integralPoint n).commutes x

/-- There are infinitely many distinct generic fibres of sections of the
quotient. None factors through the cover even as a morphism of schemes. -/
theorem infinite_section_generic_fibres :
    {p : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of QuotientRing) |
      (∃ q : Spec (CommRingCat.of sixthRing) ⟶ Spec (CommRingCat.of QuotientRing),
        q ≫ Spec.algebraMap sixthRing QuotientRing = 𝟙 _ ∧
        Spec.algebraMap sixthRing ℚ ≫ q = p) ∧
      ¬ ∃ f, f ≫ quotientProjection = p}.Infinite := by
  let point := fun n ↦ Spec.map (CommRingCat.ofHom (rationalPoint n).toRingHom)
  have hi : Function.Injective point := by
    intro m n h
    apply rationalPoint_injective
    apply AlgHom.ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x
  refine (Set.infinite_range_of_injective hi).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨⟨integralSection n, integralSection_over_base n, ?_⟩, ?_⟩
  · unfold integralSection Spec.algebraMap
    rw [← Spec.map_comp]
    rfl
  · rintro ⟨f, hf⟩
    obtain ⟨φ, rfl⟩ := Spec.map_surjective f
    unfold quotientProjection at hf
    rw [← Spec.map_comp] at hf
    apply no_rational_lift n
    exact ⟨φ.hom, fun x ↦ DFunLike.congr_fun
      (congrArg CommRingCat.Hom.hom (Spec.map_injective hf)) x⟩

end Arithmetic

end Q478.Cone.QuotientModel
