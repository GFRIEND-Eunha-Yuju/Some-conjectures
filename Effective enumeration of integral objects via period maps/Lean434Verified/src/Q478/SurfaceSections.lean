import Q478.SurfaceCrossing
import Q478.BranchIntegral
import Q478.BranchLegendre

/-!
# Integral sections of the nonnormal surface in §7

We use the given localized hypersurface and the inclusion of `ℤ[1/6]` in `ℚ`.
The closed curve `u = 3, z = 0` supplies the arithmetic sections. The involution
of the quadratic cover over `B` interchanges their two geometric lifts, although
there is no rational lift of any of the displayed sections.
-/

noncomputable section

namespace Q478.Branch.Surface.Sections

open Q478.Branch.Surface.Crossing

abbrev Ground := ↥sixthRing

theorem sixUnit : IsUnit (6 : Ground) := by
  rw [show (6 : Ground) = 2 * 3 by ring]
  exact Branch.two_unit.mul Branch.three_unit

/-- The inclusion used to take generic fibres realizes the fraction field. -/
theorem ground_fraction : IsFractionRing Ground ℚ := by
  let : FaithfulSMul Ground ℚ := (faithfulSMul_iff_algebraMap_injective Ground ℚ).mpr
    Subtype.val_injective
  apply IsFractionRing.of_field
  intro q
  refine ⟨q.num, q.den, ?_⟩
  rw [map_intCast, map_natCast, Rat.num_div_den]

section Integral

/-- Substitute an arbitrary unit on the closed Laurent line, after restricting the
whole coordinate ring of `X`. In particular all localized functions are evaluated. -/
def sectionAt (a : Groundˣ) : XRing Ground →+* Ground :=
  (atBase (RingHom.id Ground) (a : Ground) a.isUnit).comp (restrictX Ground sixUnit)

@[simp] theorem sectionAt_const (a : Groundˣ) (r : Ground) :
    sectionAt a (constX Ground r) = r := by simp [sectionAt]

@[simp] theorem sectionAt_s (a : Groundˣ) : sectionAt a (sX Ground) = a := by simp [sectionAt]
@[simp] theorem sectionAt_u (a : Groundˣ) : sectionAt a (uX Ground) = 3 := by
  simp [sectionAt, map_ofNat]
@[simp] theorem sectionAt_z (a : Groundˣ) : sectionAt a (zX Ground) = 0 := by simp [sectionAt]

theorem sectionAt_retract (a : Groundˣ) :
    (sectionAt a).comp (constX Ground) = RingHom.id Ground :=
  RingHom.ext (sectionAt_const a)

theorem sectionAt_surjective (a : Groundˣ) : Function.Surjective (sectionAt a) :=
  fun r ↦ ⟨constX Ground r, sectionAt_const a r⟩

theorem sectionAt_center (a : Groundˣ) : center Ground ≤ RingHom.ker (sectionAt a) := by
  simp [center, Ideal.span_le, Set.insert_subset_iff, RingHom.mem_ker, map_ofNat]

/-- All sections through the Jacobian subscheme are obtained uniquely this way. -/
theorem classify (x : XRing Ground →+* Ground) :
    x.comp (constX Ground) = RingHom.id Ground ∧ jacobian Ground ≤ RingHom.ker x ↔
      ∃! a : Groundˣ, sectionAt a = x := by
  rw [← (RingHom.ker_isPrime x).radical_le_iff, radical_jacobian Ground sixUnit]
  constructor
  · rintro ⟨hc, hj⟩
    let a := ((sX_unit Ground).map x).unit
    have ha : (a : Ground) = x (sX Ground) := IsUnit.unit_spec _
    have hu : x (uX Ground - 3) = 0 := RingHom.mem_ker.mp
      (hj (Ideal.subset_span (Set.mem_insert _ _)))
    rw [map_sub, map_ofNat, sub_eq_zero] at hu
    have hz : x (zX Ground) = 0 := RingHom.mem_ker.mp
      (hj (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    refine ⟨a, x_ext (fun r ↦ ?_) ((sectionAt_s a).trans ha) ((sectionAt_u a).trans hu.symm)
      ((sectionAt_z a).trans hz.symm), ?_⟩
    · exact (sectionAt_const a r).trans (DFunLike.congr_fun hc r).symm
    · intro b hb
      exact Units.ext ((sectionAt_s b).symm.trans ((DFunLike.congr_fun hb _).trans ha.symm))
  · rintro ⟨a, rfl, _⟩
    exact ⟨sectionAt_retract a, sectionAt_center a⟩

/-- The defining ideal of the image of this section over the whole arithmetic base. -/
def sectionIdeal (a : Groundˣ) : Ideal (XRing Ground) :=
  Ideal.span {sX Ground - constX Ground a, uX Ground - 3, zX Ground}

private theorem ker_le_of_retract {D B : Type*} [CommRing D] [CommRing B]
    (f : D →+* B) (g : B →+* D) (I : Ideal D)
    (h : ((Ideal.Quotient.mk I).comp g).comp f = Ideal.Quotient.mk I) : RingHom.ker f ≤ I := by
  intro b hb
  rw [RingHom.mem_ker] at hb
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← h, RingHom.comp_apply, hb, map_zero]

theorem sectionIdeal_le (a : Groundˣ) : sectionIdeal a ≤ RingHom.ker (sectionAt a) := by
  apply Ideal.span_le.mpr
  apply Set.insert_subset_iff.mpr
  refine ⟨?_, Ideal.span_le.mp (sectionAt_center a)⟩
  change sX Ground - constX Ground a ∈ RingHom.ker (sectionAt a)
  rw [RingHom.sub_mem_ker_iff, sectionAt_s, sectionAt_const]

theorem sectionAt_kernel (a : Groundˣ) : RingHom.ker (sectionAt a) = sectionIdeal a := by
  let q := Ideal.Quotient.mk (sectionIdeal a)
  have hs : q (sX Ground) = q (constX Ground a) := by
    exact sub_eq_zero.mp ((map_sub q _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_insert _ _))))
  have hu : q (uX Ground) = 3 := by
    have h : q (uX Ground - 3) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
    rw [map_sub, map_ofNat] at h
    exact sub_eq_zero.mp h
  have hz : q (zX Ground) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have he : (q.comp (constX Ground)).comp (sectionAt a) = q := by
    apply x_ext <;> simp only [RingHom.comp_apply, sectionAt_const, sectionAt_s, sectionAt_u,
      sectionAt_z, map_ofNat, map_zero, hs, hu, hz, implies_true]
  exact le_antisymm (ker_le_of_retract _ (constX Ground) _ he) (sectionIdeal_le a)

def sectionQuotient (a : Groundˣ) : (XRing Ground ⧸ sectionIdeal a) ≃+* Ground :=
  (Ideal.quotEquivOfEq (sectionAt_kernel a).symm).trans
    (RingHom.quotientKerEquivOfSurjective (sectionAt_surjective a))

theorem sectionIdeal_prime (a : Groundˣ) : (sectionIdeal a).IsPrime := by
  rw [← sectionAt_kernel]
  exact RingHom.ker_isPrime _

/-- Positive exponents, starting with 2. -/
def powerUnit (n : ℕ) : Groundˣ := (Branch.two_unit.pow (n + 1)).unit

def integral (n : ℕ) := sectionAt (powerUnit n)

def generic (n : ℕ) : XRing Ground →+* ℚ := sixthRing.subtype.comp (integral n)

@[simp] theorem integral_s (n : ℕ) : integral n (sX Ground) = 2 ^ (n + 1) :=
  (sectionAt_s _).trans (IsUnit.unit_spec _)

@[simp] theorem integral_u (n : ℕ) : integral n (uX Ground) = 3 := sectionAt_u _
@[simp] theorem integral_z (n : ℕ) : integral n (zX Ground) = 0 := sectionAt_z _

theorem coordinates (n : ℕ) :
    (integral n (sX Ground), integral n (uX Ground), integral n (zX Ground)) = singularPoint n := by
  rw [integral_s, integral_u, integral_z]
  rfl

@[simp] theorem generic_s (n : ℕ) : generic n (sX Ground) = 2 ^ (n + 1) := by
  rw [generic, RingHom.comp_apply, integral_s, map_pow, map_ofNat]

@[simp] theorem generic_u (n : ℕ) : generic n (uX Ground) = 3 := by
  rw [generic, RingHom.comp_apply, integral_u, map_ofNat]

@[simp] theorem generic_z (n : ℕ) : generic n (zX Ground) = 0 := by
  rw [generic, RingHom.comp_apply, integral_z, map_zero]

theorem generic_over_base (n : ℕ) : (generic n).comp (constX Ground) = sixthRing.subtype := by
  rw [generic, RingHom.comp_assoc, integral, sectionAt_retract, RingHom.comp_id]

/-- The image of the generic point has the very same prime ideal as the section. -/
theorem generic_kernel (n : ℕ) : RingHom.ker (generic n) = sectionIdeal (powerUnit n) := by
  rw [generic, RingHom.ker_comp_of_injective _ Subtype.val_injective, integral, sectionAt_kernel]

theorem generic_injective : Function.Injective generic := by
  intro m n h
  apply rational_coordinate_injective
  have he := DFunLike.congr_fun h (sX Ground)
  simp only [generic, RingHom.comp_apply, integral_s] at he
  exact he

theorem sectionIdeals_injective : Function.Injective (fun n ↦ sectionIdeal (powerUnit n)) := by
  intro m n h
  have hm : sX Ground - constX Ground (powerUnit m) ∈ sectionIdeal (powerUnit m) :=
    Ideal.subset_span (Set.mem_insert _ _)
  change sectionIdeal (powerUnit m) = sectionIdeal (powerUnit n) at h
  rw [h, ← sectionAt_kernel, RingHom.sub_mem_ker_iff, sectionAt_s, sectionAt_const] at hm
  apply generic_injective
  rw [generic, generic, integral, integral, Units.ext hm]

/-- The quadratic equation has no rational root for these generic fibres. -/
theorem no_rational_lift (n : ℕ) : fibre (generic n) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have h := (fibre_coordinates hy).1
  rw [generic_s] at h
  have hge : (1 : ℚ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
  nlinarith [sq_nonneg (2 * y (tY Ground) - 1)]

theorem no_integral_lift (n : ℕ) : fibre (integral n) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  have h : sixthRing.subtype.comp y ∈ fibre (generic n) := by
    change (sixthRing.subtype.comp y).comp (ν Ground) = generic n
    rw [RingHom.comp_assoc, show y.comp (ν Ground) = integral n from hy]
    rfl
  rw [no_rational_lift] at h
  exact h

end Integral

section Density

open Polynomial PrimeSpectrum

/-- The points on the arithmetic spectrum underlying the generic fibres. -/
def sectionPrime (n : ℕ) : PrimeSpectrum (XRing Ground) :=
  ⟨RingHom.ker (generic n), RingHom.ker_isPrime _⟩

theorem sectionPrime_injective : Function.Injective sectionPrime := by
  intro m n h
  apply sectionIdeals_injective
  change sectionIdeal (powerUnit m) = sectionIdeal (powerUnit n)
  rw [← generic_kernel, ← generic_kernel]
  exact congrArg PrimeSpectrum.asIdeal h

/-- A Laurent function vanishing at all the chosen units vanishes identically.
Clear the localized denominator and apply the root bound in `Ground[s]`. -/
theorem laurent_vanishing (f : Base Ground)
    (h : ∀ n : ℕ, atBase (RingHom.id Ground) (powerUnit n : Ground) (powerUnit n).isUnit f = 0) :
    f = 0 := by
  obtain ⟨⟨p, d⟩, hp⟩ := IsLocalization.surj (.powers (X : Ground[X])) f
  change f * algebraMap Ground[X] (Base Ground) d.val = algebraMap Ground[X] (Base Ground) p at hp
  have hi : Function.Injective (fun n ↦ (powerUnit n : Ground)) := by
    intro m n he
    apply rational_coordinate_injective
    exact congrArg sixthRing.subtype he
  have hz : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨n, rfl⟩
    have he := congrArg (atBase (RingHom.id Ground) (powerUnit n : Ground) (powerUnit n).isUnit) hp
    rw [map_mul, h n, zero_mul, atBase, IsLocalization.Away.lift_eq] at he
    exact he.symm
  apply (IsLocalization.map_units (Base Ground) d).mul_right_cancel
  rw [hp, hz, map_zero, zero_mul]

/-- The common vanishing ideal is the conductor centre itself, over the
whole arithmetic base. -/
theorem vanishing_sections : vanishingIdeal (Set.range sectionPrime) = center Ground := by
  ext b
  rw [mem_vanishingIdeal, ← kernelX Ground sixUnit, RingHom.mem_ker]
  constructor
  · intro h
    apply laurent_vanishing
    intro n
    have hb : generic n b = 0 := RingHom.mem_ker.mp (h (sectionPrime n) ⟨n, rfl⟩)
    exact sixthRing.subtype_injective (hb.trans (map_zero sixthRing.subtype).symm)
  · rintro hb _ ⟨n, rfl⟩
    change b ∈ RingHom.ker (generic n)
    rw [generic_kernel, ← sectionAt_kernel]
    apply sectionAt_center
    rw [← kernelX Ground sixUnit, RingHom.mem_ker, hb]

theorem closure_sections : closure (Set.range sectionPrime) = zeroLocus (jacobian Ground) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishing_sections,
    ← radical_jacobian Ground sixUnit, zeroLocus_radical]

end Density

section Schemes

open AlgebraicGeometry CategoryTheory

/-- The original surface over the arithmetic base and the finite normalization map. -/
def structureMap := Spec.map (CommRingCat.ofHom (constX Ground))
def normalizationMap := Spec.map (CommRingCat.ofHom (ν Ground))

def curveMap := Spec.map (CommRingCat.ofHom (restrictX Ground sixUnit))

theorem curve_closed : IsClosedImmersion curveMap :=
  IsClosedImmersion.spec_of_surjective _ (restrictX_surjective Ground sixUnit)

def integralSection (n : ℕ) := Spec.map (CommRingCat.ofHom (integral n))
def genericPoint (n : ℕ) := Spec.map (CommRingCat.ofHom (generic n))

theorem section_closed (n : ℕ) : IsClosedImmersion (integralSection n) :=
  IsClosedImmersion.spec_of_surjective _ (sectionAt_surjective _)

theorem section_on_curve (n : ℕ) :
    Spec.map (CommRingCat.ofHom (atBase (RingHom.id Ground) (powerUnit n : Ground)
      (powerUnit n).isUnit)) ≫ curveMap = integralSection n := by
  unfold curveMap integralSection
  rw [← Spec.map_comp]
  rfl

theorem over_base (n : ℕ) : integralSection n ≫ structureMap = 𝟙 _ := by
  unfold integralSection structureMap
  rw [← Spec.map_comp, Spec.map_eq_id]
  exact CommRingCat.hom_ext (sectionAt_retract (powerUnit n))

theorem extension (n : ℕ) :
    Spec.algebraMap Ground ℚ ≫ integralSection n = genericPoint n := by
  unfold Spec.algebraMap integralSection genericPoint
  rw [← Spec.map_comp]
  rfl

theorem point_over_base (n : ℕ) : genericPoint n ≫ structureMap = Spec.algebraMap Ground ℚ := by
  rw [← extension, Category.assoc, over_base, Category.comp_id]

theorem genericPoint_injective : Function.Injective genericPoint := by
  intro m n h
  exact generic_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective h))

theorem no_generic_factor (n : ℕ) : ¬ ∃ f, f ≫ normalizationMap = genericPoint n := by
  rintro ⟨f, hf⟩
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  unfold normalizationMap genericPoint at hf
  rw [← Spec.map_comp] at hf
  have hy : φ.hom ∈ fibre (generic n) :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hf)
  rw [no_rational_lift] at hy
  exact hy

/-- Infinitely many distinct rational points with integral sections on the indicated
closed curve. Even as scheme morphisms they do not factor through the normalization. -/
theorem infinite_section_generic_fibres :
    {p : Spec (CommRingCat.of ℚ) ⟶ Spec (CommRingCat.of (XRing Ground)) |
      p ≫ structureMap = Spec.algebraMap Ground ℚ ∧
      (∃ q : Spec (CommRingCat.of Ground) ⟶ Spec (CommRingCat.of (XRing Ground)),
        q ≫ structureMap = 𝟙 _ ∧ (∃ c, c ≫ curveMap = q) ∧
        Spec.algebraMap Ground ℚ ≫ q = p) ∧
      ¬ ∃ f, f ≫ normalizationMap = p}.Infinite := by
  refine (Set.infinite_range_of_injective genericPoint_injective).mono ?_
  rintro _ ⟨n, rfl⟩
  exact ⟨point_over_base n,
    ⟨integralSection n, over_base n, ⟨_, section_on_curve n⟩, extension n⟩, no_generic_factor n⟩

end Schemes

section Involution

/-- Conjugation of the actual quadratic algebra over `B`. -/
def reflection : YRing Ground →+* YRing Ground := starRingEnd _

@[simp] theorem reflection_scalar (b : Coeff Ground) :
    reflection (iY Ground b) = iY Ground b := by
  ext <;> simp [reflection, starRingEnd_apply, iY]

@[simp] theorem reflection_t : reflection (tY Ground) = 1 - tY Ground := by
  apply QuadraticAlgebra.ext
  · change 0 + (1 : Coeff Ground) * 1 = 1 - 0
    ring
  · change -(1 : Coeff Ground) = 0 - 1
    ring

@[simp] theorem reflection_u : reflection (uY Ground) = uY Ground := reflection_scalar _

@[simp] theorem reflection_const (r : Ground) :
    reflection (constY Ground r) = constY Ground r := reflection_scalar _

@[simp] theorem reflection_sq : reflection.comp reflection = RingHom.id _ :=
  RingHom.ext fun _ ↦ starRingEnd_self_apply _

/-- The fixed ring is exactly `B`. This calculation does not invert `u-3`. -/
theorem fixed_iff (b : YRing Ground) : reflection b = b ↔ b ∈ (iY Ground).range := by
  constructor
  · intro h
    have he := congrArg QuadraticAlgebra.re h
    simp only [reflection, starRingEnd_apply, QuadraticAlgebra.re_star, one_mul,
      add_eq_left] at he
    exact ⟨b.re, QuadraticAlgebra.ext rfl he.symm⟩
  · rintro ⟨c, rfl⟩
    exact reflection_scalar _

/-- Conjugation changes the sign of `z` over `X`. -/
theorem reflection_z : reflection (ν Ground (zX Ground)) = -ν Ground (zX Ground) := by
  rw [ν_z, map_mul, map_sub, reflection_u, map_ofNat, map_sub, map_mul, map_ofNat,
    reflection_t, map_one]
  ring

abbrev Switch := Multiplicative (ZMod 2)

def flip : Switch := Multiplicative.ofAdd 1

theorem switch_cases : ∀ g : Switch, g = 1 ∨ g = flip := by decide

theorem flip_ne : flip ≠ 1 := by decide

theorem flip_sq : flip * flip = 1 := by decide

variable {K : Type*} [Field K]

private def act (g : Switch) (y : YRing Ground →+* K) :=
  if g = 1 then y else y.comp reflection

/-- The order-two action by precomposition on the field-valued points of `Y`. -/
scoped instance switchAction : MulAction Switch (YRing Ground →+* K) where
  smul := act
  one_smul y := by change act 1 y = y; simp [act]
  mul_smul g h y := by
    change act (g * h) y = act g (act h y)
    rcases switch_cases g with rfl | rfl <;> rcases switch_cases h with rfl | rfl <;>
      simp [act, flip_sq, flip_ne, RingHom.comp_assoc]

@[simp] theorem flip_smul (y : YRing Ground →+* K) : flip • y = y.comp reflection := by
  change (if flip = 1 then y else y.comp reflection) = _
  simp [flip_ne]

/-- Exact stabilizer test, without any assumption on the two roots. -/
theorem flip_fixed (y : YRing Ground →+* K) : flip • y = y ↔ 4 * y (ν Ground (sX Ground)) = 1 := by
  have ha : y (tY Ground) * (1 - y (tY Ground)) = y (ν Ground (sX Ground)) := by
    rw [ν_s, map_mul, map_sub, map_one]
  rw [flip_smul, ← branch_iff _ _ ha]
  constructor
  · intro h
    simpa using (DFunLike.congr_fun h (tY Ground)).symm
  · intro h
    apply y_ext <;> simp [h.symm]

open scoped Classical in
theorem stabilizer (y : YRing Ground →+* K) :
    MulAction.stabilizer Switch y =
      if 4 * y (ν Ground (sX Ground)) = 1 then ⊤ else ⊥ := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  rcases switch_cases g with rfl | rfl
  · simp
  · rw [flip_fixed]
    split <;> simp_all [flip_ne]

/-- The involution is over `B`. It preserves the point downstairs precisely at a
fixed point or above `u=3`. -/
theorem flip_same_image (y : YRing Ground →+* K) :
    (flip • y).comp (ν Ground) = y.comp (ν Ground) ↔
      4 * y (ν Ground (sX Ground)) = 1 ∨ y (uY Ground) = 3 := by
  rw [crossing_iff sixUnit, flip_fixed]
  simp [flip_smul, and_self]

/-- On the curve, the normalization fibre is exactly one orbit whenever it has a
point. The calculation uses equality of the maps on all constants as well. -/
theorem fibre_orbit {x : XRing Ground →+* K} (hu : x (uX Ground) = 3)
    {y : YRing Ground →+* K} (hy : y ∈ fibre x) :
    fibre x = MulAction.orbit Switch y := by
  change y.comp (ν Ground) = x at hy
  subst x
  have hyu : y (uY Ground) = 3 := by simpa using hu
  ext v
  change (v.comp (ν Ground) = y.comp (ν Ground)) ↔ ∃ g : Switch, g • y = v
  rw [crossing_iff sixUnit]
  constructor
  · rintro (rfl | ⟨hc, hvu, _, ht⟩)
    · exact ⟨1, one_smul _ _⟩
    refine ⟨flip, ?_⟩
    rw [flip_smul]
    apply y_ext
    · intro r
      rw [RingHom.comp_apply, reflection_const, hc]
    · rw [RingHom.comp_apply, reflection_u, hyu, hvu]
    · rw [RingHom.comp_apply, reflection_t, map_sub, map_one, ht, sub_sub_cancel]
  · rintro ⟨g, rfl⟩
    rw [← crossing_iff sixUnit]
    rcases switch_cases g with rfl | rfl
    · rw [one_smul]
    · exact (flip_same_image y).mpr (.inr hyu)

/-- The two elliptic parameters of the paper are both in the Legendre open and
their ordered pair of invariants is constant on this action. -/
theorem legendre_pair (y : YRing Ground →+* K) (g : Switch) :
    y (tY Ground) ≠ 0 ∧ y (tY Ground) ≠ 1 ∧ y (uY Ground) ≠ 0 ∧ y (uY Ground) ≠ 1 ∧
    (legendreJ ((g • y) (tY Ground)), legendreJ ((g • y) (uY Ground))) =
      (legendreJ (y (tY Ground)), legendreJ (y (uY Ground))) := by
  obtain ⟨ht, ht', hu, hu'⟩ := openY y
  refine ⟨ht, ht', hu, hu', ?_⟩
  rcases switch_cases g with rfl | rfl
  · rw [one_smul]
  · simp [legendreJ_reflection]

open scoped Classical in
/-- In any field specialization, the extra stabilizer occurs precisely when
`2^(n+3) = 1`. Thus freeness over the complex numbers is not a blanket
freeness assertion in positive characteristic. -/
theorem specialized_stabilizer (n : ℕ) (ι : Ground →+* K) {y : YRing Ground →+* K}
    (hy : y ∈ fibre (ι.comp (integral n))) :
    MulAction.stabilizer Switch y = if (2 : K) ^ (n + 3) = 1 then ⊤ else ⊥ := by
  have h : 4 * y (ν Ground (sX Ground)) = (2 : K) ^ (n + 3) := by
    have he : y (ν Ground (sX Ground)) = ι (integral n (sX Ground)) :=
      DFunLike.congr_fun (show y.comp (ν Ground) = ι.comp (integral n) from hy) _
    rw [he, integral_s, map_pow, map_ofNat, show n + 3 = n + 1 + 2 by rfl, pow_add _ (n + 1)]
    ring
  rw [stabilizer, h]

end Involution

section Complex

/-- Extend the original integral section to a complex point of `X`. -/
def complexPoint (n : ℕ) := (algebraMap ℚ ℂ).comp (generic n)

@[simp] theorem complexPoint_u (n : ℕ) : complexPoint n (uX Ground) = 3 := by
  rw [complexPoint, RingHom.comp_apply, generic_u, map_ofNat]

theorem complexPoint_unbranched (n : ℕ) : 4 * complexPoint n (sX Ground) ≠ 1 := by
  have hs : 4 * generic n (sX Ground) ≠ 1 := by
    rw [generic_s]
    have hge : (1 : ℚ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    linarith
  have h := ((algebraMap ℚ ℂ).injective.ne hs)
  rw [map_mul, map_ofNat, map_one] at h
  exact h

/-- Above each generic point of our family there are exactly two complex lifts.
The switch acts transitively with trivial stabilizers on these lifts. -/
theorem two_lifts (n : ℕ) :
    (fibre (complexPoint n)).ncard = 2 ∧
    ∀ y ∈ fibre (complexPoint n), fibre (complexPoint n) = MulAction.orbit Switch y ∧
      MulAction.stabilizer Switch y = ⊥ ∧ flip • y ≠ y := by
  classical
  have hu := complexPoint_u n
  have hs := complexPoint_unbranched n
  refine ⟨by rw [geometric_fibre sixUnit, ite_eq_left ⟨hu, hs⟩], ?_⟩
  intro y hy
  have h : 4 * y (ν Ground (sX Ground)) ≠ 1 := by
    change 4 * (y.comp (ν Ground)) (sX Ground) ≠ 1
    rwa [show y.comp (ν Ground) = complexPoint n from hy]
  exact ⟨fibre_orbit hu hy, by rw [stabilizer, ite_eq_right h], (flip_fixed y).not.mpr h⟩

end Complex

section Ramification

/-- The branch value is itself an integral section of the very same curve. -/
def half : Groundˣ := Branch.two_unit.unit⁻¹

def quarter := sectionAt (half * half)

theorem half_relation : (half : Ground) = 1 - (half : Ground) := by
  have h : 2 * (half : Ground) = 1 := Branch.two_unit.mul_val_inv
  linear_combination h

theorem quarter_branch : 4 * quarter (sX Ground) = 1 := by
  have h : 2 * (half : Ground) = 1 := Branch.two_unit.mul_val_inv
  rw [quarter, sectionAt_s]
  change 4 * ((half : Ground) * (half : Ground)) = 1
  linear_combination (2 * (half : Ground) + 1) * h

/-- The lift at the branch value over `ℤ[1/6]`, including both open parameters. -/
def halfPoint : YRing Ground →+* Ground :=
  yAt quarter (half : Ground) (by rw [← half_relation, quarter, sectionAt_s]; rfl)

@[simp] theorem halfPoint_t : halfPoint (tY Ground) = (half : Ground) := yAt_t _ _ _

theorem halfPoint_over : halfPoint.comp (ν Ground) = quarter := by
  apply yAt_mem
  rw [quarter, sectionAt_u, sectionAt_z, sub_self, zero_mul]

/-- Specializing the branch section to any field preserves its unique lift and
its full stabilizer. All coefficient maps must agree since the fibre is over `X`. -/
theorem branch_lift {K : Type*} [Field K] (ι : Ground →+* K) :
    fibre (ι.comp quarter) = {ι.comp halfPoint} ∧
      MulAction.stabilizer Switch (ι.comp halfPoint) = ⊤ := by
  classical
  have hy : ι.comp halfPoint ∈ fibre (ι.comp quarter) := by
    change (ι.comp halfPoint).comp (ν Ground) = _
    rw [RingHom.comp_assoc, halfPoint_over]
  have hu : (ι.comp quarter) (uX Ground) = 3 := by
    rw [RingHom.comp_apply, quarter, sectionAt_u, map_ofNat]
  have hs : 4 * (ι.comp halfPoint) (ν Ground (sX Ground)) = 1 := by
    rw [RingHom.comp_apply, ← RingHom.comp_apply halfPoint, halfPoint_over]
    simpa only [map_mul, map_ofNat, map_one] using congrArg ι quarter_branch
  refine ⟨?_, by rw [stabilizer, ite_eq_left hs]⟩
  rw [fibre_orbit hu hy]
  ext y
  change (∃ g : Switch, g • ι.comp halfPoint = y) ↔ y = ι.comp halfPoint
  constructor
  · rintro ⟨g, rfl⟩
    rcases switch_cases g with rfl | rfl
    · exact one_smul _ _
    · exact (flip_fixed _).mpr hs
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

end Ramification

section Invariants

variable {D K : Type*} [CommRing D] [Field K]

/-- Regular function of a unit `v`, using its inverse in the ring itself. -/
def regularJ (v : D) (hv : IsUnit v) : D :=
  256 * (1 - v) ^ 3 * (↑hv.unit⁻¹ : D) ^ 2

theorem regularJ_apply (f : D →+* K) (v : D) (hv : IsUnit v) :
    f (regularJ v hv) = 256 * (1 - f v) ^ 3 / (f v) ^ 2 := by
  have hi := congrArg f hv.mul_val_inv
  rw [map_mul, map_one] at hi
  rw [regularJ, map_mul, map_mul, map_ofNat, map_pow, map_pow, map_sub, map_one,
    eq_div_iff (pow_ne_zero 2 (hv.map f).ne_zero), mul_assoc, ← mul_pow,
    mul_comm _ (f v), hi, one_pow, mul_one]

/-- Both regular invariants are already in `B`, before adjoining `z` or `t`. -/
def firstJ : Coeff Ground := regularJ (sCoord (Punctured Ground)) (s_unit _)

theorem uOpen : IsUnit (uCoord Ground * (1 - uCoord Ground)) := by
  have h := (t_unit Ground).map (baseConst (Punctured Ground))
  rw [map_mul, map_sub, map_one] at h
  exact h

def secondJ : Coeff Ground := regularJ _ uOpen

/-- The two scalar functions pull back to the two Legendre invariants on `Y`.
This only concerns regular functions, with no marked elliptic curves as input. -/
theorem j_descent {x : XRing Ground →+* K} {y : YRing Ground →+* K} (hy : y ∈ fibre x) :
    (x (iX Ground firstJ), x (iX Ground secondJ)) =
      (legendreJ (y (tY Ground)), legendreJ (y (uY Ground))) := by
  have hu : x (uX Ground) = y (uY Ground) := by
    rw [← show y.comp (ν Ground) = x from hy, RingHom.comp_apply, ν_u]
  change ((x.comp (iX Ground)) firstJ, (x.comp (iX Ground)) secondJ) = _
  rw [firstJ, secondJ, regularJ_apply, regularJ_apply _ _ uOpen,
    map_mul (x.comp (iX Ground)), map_sub (x.comp (iX Ground)), map_one (x.comp (iX Ground)),
    legendreJ_descends, legendreJ_descends, (fibre_coordinates hy).1, ← hu]
  rfl

/-- Both `j` values of the complex product come from integral functions on the
section, even though its first Legendre parameter has no rational lift. -/
theorem integral_j (n : ℕ) {y : YRing Ground →+* ℂ} (hy : y ∈ fibre (complexPoint n)) :
    let ι := (algebraMap ℚ ℂ).comp sixthRing.subtype
    (ι (integral n (iX Ground firstJ)), ι (integral n (iX Ground secondJ))) =
      (legendreJ (y (tY Ground)), legendreJ (3 : ℂ)) := by
  have hu : y (uY Ground) = 3 := by
    rw [← ν_u, ← RingHom.comp_apply, show y.comp (ν Ground) = complexPoint n from hy,
      complexPoint_u]
  rw [← hu]
  exact j_descent hy

end Invariants

end Q478.Branch.Surface.Sections
