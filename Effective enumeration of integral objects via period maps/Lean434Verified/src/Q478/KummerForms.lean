import Q478.DyadicIntegral

/-!
# The Kummer forms in Example 5.2

`KummerAlg a` represents solutions of `z² = a`. We test equivariance on algebra-valued
points, including the universal point of μ₂, so the argument works over any commutative
ring. `AffineMuTwoTorsor.exists_model` recovers a unit equation over a PID from a
faithfully flat algebra with a simply transitive natural action. It uses the two weights
of the universal action, faithfully flat descent of the invariants and principality of
an ideal pairing the weight-one elements. Over ℚ the resulting isomorphism criterion
is exactly the relation in `exactly_once`. The theorem `affine_twelve_classes` uses
scalar extension on algebra-valued points to characterize the rational affine torsors
that extend to the dyadic base, up to rational equivariant isomorphism.
-/

namespace Q478.Twelve

open QuadraticAlgebra

universe u v

section Kummer

variable {R : Type u} [CommRing R] {a b : R}

/-- The coordinate algebra of `z² = a`, including the split case. -/
abbrev KummerAlg (a : R) := QuadraticAlgebra R a 0

theorem kummer_omega_sq (a : R) : (ω : KummerAlg a) ^ 2 = algebraMap R (KummerAlg a) a := by
  simp [omega_pow_two_eq_add, Algebra.algebraMap_eq_smul_one]

variable {S : Type v} [CommRing S] [Algebra R S]

theorem kummer_point_sq (f : KummerAlg a →ₐ[R] S) : f ω ^ 2 = algebraMap R S a := by
  rw [← map_pow, kummer_omega_sq, AlgHom.commutes]

/-- Multiplication by an `S`-valued point of μ₂ on the roots of `z² = a` in `S`. -/
def muTwoAct (u : S) (hu : u ^ 2 = 1) (f : KummerAlg a →ₐ[R] S) : KummerAlg a →ₐ[R] S :=
  QuadraticAlgebra.lift ⟨u * f ω, by
    rw [← sq, mul_pow, hu, one_mul, kummer_point_sq, zero_smul, add_zero,
      Algebra.algebraMap_eq_smul_one]⟩

@[simp]
theorem muTwoAct_omega (u : S) (hu : u ^ 2 = 1) (f : KummerAlg a →ₐ[R] S) :
    muTwoAct u hu f ω = u * f ω := by
  simp [muTwoAct]

theorem muTwoAct_one (f : KummerAlg a →ₐ[R] S) : muTwoAct 1 (one_pow 2) f = f := by
  apply QuadraticAlgebra.algHom_ext
  simp

theorem muTwoAct_mul (u v : S) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (f : KummerAlg a →ₐ[R] S) :
    muTwoAct (u * v) (by rw [mul_pow, hu, hv, one_mul]) f = muTwoAct u hu (muTwoAct v hv f) := by
  apply QuadraticAlgebra.algHom_ext
  simp [mul_assoc]

theorem muTwoAct_natural {T : Type*} [CommRing T] [Algebra R T] (g : S →ₐ[R] T)
    (u : S) (hu : u ^ 2 = 1) (f : KummerAlg a →ₐ[R] S) :
    g.comp (muTwoAct u hu f) = muTwoAct (g u) (by rw [← map_pow, hu, map_one]) (g.comp f) := by
  apply QuadraticAlgebra.algHom_ext
  simp

/-- For a unit coefficient, any two roots over the same algebra differ by a unique μ₂ point. -/
theorem kummer_simply_transitive (ha : IsUnit a) (f g : KummerAlg a →ₐ[R] S) :
    ∃! u : S, ∃ hu : u ^ 2 = 1, muTwoAct u hu f = g := by
  have hf₂ : IsUnit (f ω ^ 2) := by rw [kummer_point_sq]; exact ha.map (algebraMap R S)
  have hf := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp hf₂
  obtain ⟨u, hu⟩ := (IsUnit.isUnit_iff_mulRight_bijective.mp hf).2 (g ω)
  change u * f ω = g ω at hu
  have hu₂ : u ^ 2 = 1 := by
    apply hf₂.mul_right_cancel
    rw [← mul_pow, hu, one_mul, kummer_point_sq, kummer_point_sq]
  refine ⟨u, ⟨hu₂, QuadraticAlgebra.algHom_ext ((muTwoAct_omega u hu₂ f).trans hu)⟩, ?_⟩
  rintro v ⟨hv, h⟩
  apply hf.mul_right_cancel
  rw [hu, ← muTwoAct_omega v hv f, h]

/-- On points the algebra isomorphism acts contravariantly, by precomposition. -/
def MuTwoEquivariant (e : KummerAlg a ≃ₐ[R] KummerAlg b) : Prop :=
  ∀ (T : Type u) [CommRing T] [Algebra R T] (u : T) (hu : u ^ 2 = 1)
    (f : KummerAlg b →ₐ[R] T),
    (muTwoAct u hu f).comp e.toAlgHom = muTwoAct u hu (f.comp e.toAlgHom)

/-- Existence of a μ₂-equivariant isomorphism of the two coordinate algebras. -/
def KummerIso (a b : R) : Prop :=
  ∃ e : KummerAlg a ≃ₐ[R] KummerAlg b, MuTwoEquivariant e

/-- Test at the universal root of unity over `KummerAlg b`. Comparing the constant
coefficients in `e(ω)(u z) = u e(ω)(z)` avoids any cancellation of `2`. -/
theorem MuTwoEquivariant.re_omega_eq_zero {e : KummerAlg a ≃ₐ[R] KummerAlg b}
    (he : MuTwoEquivariant e) : (e ω).re = 0 := by
  let T := KummerAlg (1 : KummerAlg b)
  let i : KummerAlg b →ₐ[R] T := IsScalarTower.toAlgHom R (KummerAlg b) T
  have hi (x : KummerAlg b) : (i x).im = 0 := rfl
  have hu : (ω : T) ^ 2 = 1 := by rw [kummer_omega_sq, map_one]
  have h := DFunLike.congr_fun (he T ω hu i) ω
  rw [AlgHom.comp_apply, muTwoAct_omega, AlgHom.comp_apply] at h
  change (e ω).re • (1 : T) + (e ω).im • ((ω : T) * i ω) = (ω : T) * i (e ω) at h
  simpa [T, hi] using congrArg (fun z : T ↦ z.re.re) h

/-- Classification of the explicit Kummer algebras by unit rescaling of the generator. -/
theorem kummerIso_iff_unit (a b : R) :
    KummerIso a b ↔ ∃ q : Rˣ, a = b * (q : R) ^ 2 := by
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨q, hq⟩ := isUnit_im_omega_of_algEquiv e
    refine ⟨q, ?_⟩
    have h : e ω * e ω = algebraMap R (KummerAlg b) a := by
      rw [← map_mul, ← sq, kummer_omega_sq, AlgEquiv.commutes]
    simpa [he.re_omega_eq_zero, hq, sq, mul_assoc] using (congrArg re h).symm
  · rintro ⟨q, hq⟩
    let e : KummerAlg a ≃ₐ[R] KummerAlg b :=
      changeGeneratorEquiv b 0 q 0 (by simpa [mul_comm] using hq) (by simp)
    have he : e ω = (q : R) • (ω : KummerAlg b) := by simp [e]
    refine ⟨e, ?_⟩
    intro T _ _ u hu f
    apply QuadraticAlgebra.algHom_ext
    simp [he]

/-- The ratio of two units is a square in the unit group precisely for isomorphic forms. -/
theorem kummerIso_units_iff (a b : Rˣ) :
    KummerIso (a : R) (b : R) ↔ IsSquare (a / b) := by
  rw [kummerIso_iff_unit, isSquare_iff_exists_sq]
  apply exists_congr
  intro q
  rw [div_eq_iff_eq_mul, mul_comm (q ^ 2), ← Units.val_inj]
  rfl

theorem KummerIso.symm (h : KummerIso a b) : KummerIso b a := by
  obtain ⟨q, hq⟩ := (kummerIso_iff_unit _ _).mp h
  exact (kummerIso_iff_unit _ _).mpr ⟨q⁻¹, by
    rw [hq, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]⟩

/-- A change of base preserves isomorphism of these forms. -/
theorem KummerIso.map {B : Type*} [CommRing B] (h : KummerIso a b) (f : R →+* B) :
    KummerIso (f a) (f b) := by
  obtain ⟨q, hq⟩ := (kummerIso_iff_unit a b).mp h
  refine (kummerIso_iff_unit _ _).mpr ⟨Units.map f.toMonoidHom q, ?_⟩
  rw [hq, map_mul, map_pow]
  rfl

/-- For unit coefficients over an integrally closed domain the generic fibre also
reflects equivariant isomorphism. -/
theorem kummerIso_fractionRing_iff (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
    [IsIntegrallyClosed R] (a b : Rˣ) :
    KummerIso (algebraMap R K a) (algebraMap R K b) ↔ KummerIso (a : R) (b : R) := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (algebraMap R K)⟩
  let g : Rˣ →* Kˣ := Units.map (algebraMap R K).toMonoidHom
  change KummerIso (g a : K) (g b : K) at h
  rw [kummerIso_units_iff, ← map_div] at h
  obtain ⟨r, hr⟩ := h.exists_sq
  have hs : algebraMap R K ((a / b : Rˣ) : R) = (r : K) ^ 2 := congrArg Units.val hr
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (x := (r : K)) (by decide : 0 < 2) (by rw [← hs]; exact isIntegral_algebraMap)
  have hq₂ : q ^ 2 = ((a / b : Rˣ) : R) := by
    apply IsFractionRing.injective R K
    rw [map_pow, hq, hs]
  have hu : IsUnit q := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), hq₂]
    exact (a / b).isUnit
  rw [kummerIso_units_iff, isSquare_iff_exists_sq]
  exact ⟨hu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val, hu.unit_spec, hq₂])⟩

/-- The finite free root algebra gives an fppf cover over which the form becomes `z² = 1`. -/
theorem kummer_fppf_trivialization (ha : IsUnit a) :
    Module.FaithfullyFlat R (KummerAlg a) ∧ Algebra.FinitePresentation R (KummerAlg a) ∧
      KummerIso (algebraMap R (KummerAlg a) a) 1 := by
  have hfp : Module.FinitePresentation R (KummerAlg a) :=
    Module.finitePresentation_of_projective R (KummerAlg a)
  have hω : IsUnit (ω : KummerAlg a) := by
    rw [← isUnit_pow_iff (by decide : 2 ≠ 0), kummer_omega_sq]
    exact ha.map (algebraMap R (KummerAlg a))
  refine ⟨Module.FaithfullyFlat.of_linearEquiv R _ (basis a 0).repr, inferInstance, ?_⟩
  exact (kummerIso_iff_unit _ _).mpr ⟨hω.unit, by rw [hω.unit_spec, one_mul, kummer_omega_sq]⟩

end Kummer

section Affine

/-! ## Recovering the equation of an affine μ₂-torsor over a PID -/

/-- Affine μ₂-torsor in functor-of-points form. The algebra is faithfully flat and
μ₂ acts naturally and simply transitively whenever points exist. -/
structure AffineMuTwoTorsor (R A : Type u) [CommRing R] [CommRing A] [Algebra R A] where
  flat : Module.FaithfullyFlat R A
  act : ∀ {T : Type u} [CommRing T] [Algebra R T],
    (u : T) → u ^ 2 = 1 → (A →ₐ[R] T) → (A →ₐ[R] T)
  one : ∀ {T : Type u} [CommRing T] [Algebra R T] (f : A →ₐ[R] T), act 1 (one_pow 2) f = f
  mul : ∀ {T : Type u} [CommRing T] [Algebra R T] (u v : T) (hu : u ^ 2 = 1) (hv : v ^ 2 = 1)
    (f : A →ₐ[R] T), act (u * v) (by rw [mul_pow, hu, hv, one_mul]) f = act u hu (act v hv f)
  natural : ∀ {S T : Type u} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (u : S) (hu : u ^ 2 = 1) (f : A →ₐ[R] S),
    g.comp (act u hu f) = act (g u) (by rw [← map_pow, hu, map_one]) (g.comp f)
  principal : ∀ {T : Type u} [CommRing T] [Algebra R T] (f g : A →ₐ[R] T),
    ∃! u : T, ∃ hu : u ^ 2 = 1, act u hu f = g

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- A unit gives an affine μ₂-torsor over the base. -/
def kummerTorsor {a : R} (ha : IsUnit a) : AffineMuTwoTorsor R (KummerAlg a) where
  flat := (kummer_fppf_trivialization ha).1
  act := muTwoAct
  one := muTwoAct_one
  mul := muTwoAct_mul
  natural := muTwoAct_natural
  principal := kummer_simply_transitive ha

namespace AffineMuTwoTorsor

variable (P : AffineMuTwoTorsor R A)

/-- The equation `z² = a` presents the given torsor by a μ₂-equivariant algebra isomorphism. -/
def HasModel (a : R) : Prop :=
  ∃ e : KummerAlg a ≃ₐ[R] A, ∀ (T : Type u) [CommRing T] [Algebra R T]
    (u : T) (hu : u ^ 2 = 1) (f : A →ₐ[R] T),
    (P.act u hu f).comp e.toAlgHom = muTwoAct u hu (f.comp e.toAlgHom)

/-- The weight-one elements for the μ₂ action. -/
def Odd (x : A) : Prop := ∀ {T : Type u} [CommRing T] [Algebra R T]
    (u : T) (hu : u ^ 2 = 1) (f : A →ₐ[R] T), P.act u hu f x = f x * u

private theorem omega_one_sq (S : Type u) [CommRing S] : (ω : KummerAlg (1 : S)) ^ 2 = 1 := by
  rw [kummer_omega_sq, map_one]

/-- Evaluate the action at the universal μ₂-point over `A`. -/
private def coact : A →ₐ[R] KummerAlg (1 : A) :=
  P.act ω (omega_one_sq A) (IsScalarTower.toAlgHom R A _)

private theorem eval {T : Type u} [CommRing T] [Algebra R T] (u : T) (hu : u ^ 2 = 1)
    (f : A →ₐ[R] T) (y : A) :
    P.act u hu f y = f (P.coact y).re + f (P.coact y).im * u := by
  let : Algebra A T := f.toRingHom.toAlgebra
  let : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq fun r ↦ (f.commutes r).symm
  let g : KummerAlg (1 : A) →ₐ[R] T := AlgHom.restrictScalars R
    (QuadraticAlgebra.lift (a := (1 : A)) (b := 0) ⟨u, by simp [← sq, hu]⟩)
  have hg : g ω = u := by simp [g]
  have hi : g.comp (IsScalarTower.toAlgHom R A (KummerAlg (1 : A))) = f := by
    ext a
    change a • (1 : T) + (0 : A) • u = f a
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
    rfl
  have h := P.natural g ω (omega_one_sq A) (IsScalarTower.toAlgHom R A _)
  simp only [hg, hi] at h
  change g.comp P.coact = P.act u hu f at h
  rw [← h, AlgHom.comp_apply]
  change (P.coact y).re • (1 : T) + (P.coact y).im • u = _
  rw [← Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
  rfl

private theorem weights {S : Type u} [CommRing S] [Algebra R S] (v : S) (hv : v ^ 2 = 1)
    (f : A →ₐ[R] S) (y : A) :
    P.act v hv f (P.coact y).re = f (P.coact y).re ∧
    P.act v hv f (P.coact y).im = f (P.coact y).im * v := by
  let T := KummerAlg (1 : S)
  let i : S →ₐ[R] T := IsScalarTower.toAlgHom R S T
  have hi (s : S) : (i s).im = 0 := rfl
  have hr (s : S) : (i s).re = s := rfl
  have h := P.eval ω (omega_one_sq S) (i.comp (P.act v hv f)) y
  rw [P.natural, ← P.mul, P.eval, ← P.natural] at h
  simpa [T, hr, hi] using QuadraticAlgebra.ext_iff.mp h.symm

open scoped TensorProduct

private theorem descends (x : A) (h : ∀ {T : Type u} [CommRing T] [Algebra R T]
    (u : T) (hu : u ^ 2 = 1) (f : A →ₐ[R] T), P.act u hu f x = f x) :
    ∃ r : R, algebraMap R A r = x := by
  let := P.flat
  let f : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeLeft
  let g : A →ₐ[R] A ⊗[R] A := Algebra.TensorProduct.includeRight
  obtain ⟨u, ⟨hu, he⟩, _⟩ := P.principal f g
  apply (Algebra.IsEffective.of_faithfullyFlat R A x).mp
  change f x - g x = 0
  rw [← he, h, sub_self]

private theorem decompose (y : A) : ∃ r : R, ∃ x : A, P.Odd x ∧ y = algebraMap R A r + x := by
  obtain ⟨r, hr⟩ := P.descends (P.coact y).re (fun u hu f ↦ (P.weights u hu f y).1)
  refine ⟨r, (P.coact y).im, fun u hu f ↦ (P.weights u hu f y).2, ?_⟩
  rw [hr]
  simpa [P.one] using P.eval 1 (one_pow 2) (AlgHom.id R A) y

private theorem odd_mul {x y : A} (hx : P.Odd x) (hy : P.Odd y) :
    ∃ r : R, algebraMap R A r = x * y := by
  apply P.descends
  intro T _ _ u hu f
  rw [map_mul, hx, hy, mul_mul_mul_comm, ← sq, hu, mul_one, map_mul]

/-- The odd elements generate the unit ideal. Otherwise the universal root of
unity would fix the quotient point, contradicting freeness. -/
private theorem span_odd : Ideal.span {x | P.Odd x} = ⊤ := by
  let J := Ideal.span {x | P.Odd x}
  let B := A ⧸ J
  let T := KummerAlg (1 : B)
  let i : B →ₐ[R] T := IsScalarTower.toAlgHom R B T
  let f := i.comp (Ideal.Quotient.mkₐ R J)
  have h : P.act ω (omega_one_sq B) f = f := by
    apply AlgHom.ext
    intro y
    obtain ⟨r, x, hx, rfl⟩ := P.decompose y
    have hzero : f x = 0 := by
      change i (Ideal.Quotient.mk J x) = 0
      have hm : x ∈ J := Ideal.subset_span (show x ∈ {x | P.Odd x} from hx)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hm, map_zero]
    rw [map_add, hx, map_add, hzero, zero_mul, AlgHom.commutes, AlgHom.commutes]
  have he : (1 : T) = ω := (P.principal f f).unique ⟨one_pow 2, P.one f⟩ ⟨_, h⟩
  apply (Ideal.eq_top_iff_one _).mpr
  change (1 : A) ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]
  exact congrArg re he

private theorem exists_odd_mul_ne_zero (x : A) (hx : x ≠ 0) : ∃ y : A, P.Odd y ∧ x * y ≠ 0 := by
  by_contra! h
  have ha : x ∈ (Ideal.span {y | P.Odd y}).annihilator :=
    (Submodule.mem_annihilator_span _ _).mpr fun y ↦ h y y.property
  rw [P.span_odd] at ha
  exact hx (by simpa using (Submodule.mem_annihilator.mp ha 1 (Submodule.mem_top)))

/-- Pair an odd element `x` against the odd part to get an ideal of `R`. -/
private def pairingIdeal (x : A) : Ideal R where
  carrier := {r | ∃ y : A, P.Odd y ∧ algebraMap R A r = x * y}
  zero_mem' := ⟨0, by intro T _ _ u hu f; simp, by simp⟩
  add_mem' := by
    rintro r s ⟨y, hy, hr⟩ ⟨z, hz, hs⟩
    refine ⟨y + z, ?_, by rw [map_add, hr, hs, mul_add]⟩
    intro T _ _ u hu f
    rw [map_add, hy, hz, map_add, add_mul]
  smul_mem' := by
    rintro r s ⟨y, hy, hs⟩
    refine ⟨algebraMap R A r * y, ?_, ?_⟩
    · intro T _ _ u hu f
      rw [map_mul, hy, map_mul, AlgHom.commutes, AlgHom.commutes, mul_assoc]
    · rw [smul_eq_mul, map_mul, hs, mul_left_comm]

/-- The PID hypothesis makes the entire odd part free of rank one, with a unit generator. -/
private theorem odd_generator [IsDomain R] [IsPrincipalIdealRing R] :
    ∃ z : A, P.Odd z ∧ IsUnit z ∧ ∀ y : A, P.Odd y → ∃ r : R, y = algebraMap R A r * z := by
  let := P.flat
  have : Nontrivial A := (FaithfulSMul.algebraMap_injective R A).nontrivial
  obtain ⟨x, hx, hx0⟩ := P.exists_odd_mul_ne_zero 1 one_ne_zero
  obtain ⟨w, hw, hxw⟩ := P.exists_odd_mul_ne_zero x (by simpa using hx0)
  obtain ⟨c, hc⟩ := P.odd_mul hw hx
  have hc0 : c ≠ 0 := fun he ↦ hxw (by rw [mul_comm, ← hc, he, map_zero])
  let I := P.pairingIdeal x
  obtain ⟨z, hz, hd⟩ :
      ∃ z : A, P.Odd z ∧ algebraMap R A (Submodule.IsPrincipal.generator I) = x * z :=
    Submodule.IsPrincipal.generator_mem I
  have hall (y : A) (hy : P.Odd y) : ∃ r : R, y = algebraMap R A r * z := by
    obtain ⟨b, hb⟩ := P.odd_mul hx hy
    have hm : b ∈ I := ⟨y, hy, hb⟩
    obtain ⟨r, hr⟩ := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp hm
    refine ⟨r, (smul_right_inj hc0).mp ?_⟩
    have he : x * y = x * (algebraMap R A r * z) := by
      rw [← hb, hr, map_mul, hd, mul_assoc, mul_comm z]
    rw [Algebra.smul_def, Algebra.smul_def, hc, mul_assoc, he, ← mul_assoc]
  refine ⟨z, hz, Ideal.span_singleton_eq_top.mp ?_, hall⟩
  apply top_unique
  rw [← P.span_odd, Ideal.span_le]
  intro y hy
  obtain ⟨r, hr⟩ := hall y hy
  exact Ideal.mem_span_singleton'.mpr ⟨_, hr.symm⟩

/-- Over a PID every affine μ₂-torsor is presented by `z² = a` for a unit `a`. -/
theorem exists_model [IsDomain R] [IsPrincipalIdealRing R] : ∃ a : Rˣ, P.HasModel a := by
  let := P.flat
  obtain ⟨z, hz, hzu, hall⟩ := P.odd_generator
  obtain ⟨a, ha⟩ := P.odd_mul hz hz
  have hau : IsUnit a := (isUnit_map_iff (algebraMap R A) a).mp (ha.symm ▸ hzu.mul hzu)
  have hs : z * z = a • (1 : A) + (0 : R) • z := by
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, ha]
  let e : KummerAlg a →ₐ[R] A := QuadraticAlgebra.lift ⟨z, hs⟩
  have hinj : Function.Injective e := by
    rw [show e = QuadraticAlgebra.lift ⟨z, hs⟩ from rfl, lift_injective_iff,
      LinearIndependent.pair_iff]
    intro r s hrs
    let i := IsScalarTower.toAlgHom R A (KummerAlg (1 : A))
    have h := congrArg (P.act ω (omega_one_sq A) i) hrs
    have hr : r = 0 := by
      apply FaithfulSMul.algebraMap_injective R A
      rw [map_add, map_smul, map_one, map_smul, hz, map_zero] at h
      have hi : (i z).im = 0 := rfl
      simpa [hi, Algebra.algebraMap_eq_smul_one] using congrArg re h
    refine ⟨hr, FaithfulSMul.algebraMap_injective R A (hzu.mul_right_cancel ?_)⟩
    simpa [hr, Algebra.smul_def] using hrs
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨r, w, hw, rfl⟩ := P.decompose y
    obtain ⟨s, rfl⟩ := hall w hw
    refine ⟨⟨r, s⟩, ?_⟩
    change r • (1 : A) + s • z = _
    rw [← Algebra.algebraMap_eq_smul_one, Algebra.smul_def]
  refine ⟨hau.unit, ?_⟩
  rw [hau.unit_spec]
  refine ⟨AlgEquiv.ofBijective e ⟨hinj, hsurj⟩, ?_⟩
  intro T _ _ u hu f
  apply QuadraticAlgebra.algHom_ext
  rw [AlgHom.comp_apply, muTwoAct_omega, AlgHom.comp_apply]
  change P.act u hu f (e ω) = u * f (e ω)
  have he : e ω = z := by simp [e]
  rw [he, hz, mul_comm]

/-- Two equations present the same affine torsor exactly when they are equivariantly
isomorphic. Here `ha` chooses one presentation to compare with all the others. -/
theorem hasModel_iff {a : R} (ha : P.HasModel a) (b : R) :
    P.HasModel b ↔ KummerIso b a := by
  obtain ⟨e, he⟩ := ha
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans e.symm, ?_⟩
    intro T _ _ u hu f
    let f' := f.comp e.symm.toAlgHom
    have hf : f'.comp e.toAlgHom = f := by ext; simp [f']
    have h := he T u hu f'
    rw [hf] at h
    apply AlgHom.ext
    intro x
    have he' := DFunLike.congr_fun h (e.symm (g x))
    rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at he'
    exact he'.symm.trans (DFunLike.congr_fun (hg T u hu f') x)
  · rintro ⟨g, hg⟩
    refine ⟨g.trans e, ?_⟩
    intro T _ _ u hu f
    change ((P.act u hu f).comp e.toAlgHom).comp g.toAlgHom =
      muTwoAct u hu ((f.comp e.toAlgHom).comp g.toAlgHom)
    rw [he, hg T u hu (f.comp e.toAlgHom)]

end AffineMuTwoTorsor

theorem kummerTorsor_hasModel_iff {a : R} (ha : IsUnit a) (b : R) :
    (kummerTorsor ha).HasModel b ↔ KummerIso b a := Iff.rfl

end Affine

/-- The rational comparison in the multiplicative form used by `exactly_once`. -/
theorem kummerIso_iff (a b : ℚ) :
    KummerIso a b ↔ ∃ q : ℚ, q ≠ 0 ∧ a = b * q ^ 2 := by
  rw [kummerIso_iff_unit]
  constructor
  · rintro ⟨q, hq⟩
    exact ⟨q, q.ne_zero, hq⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨Units.mk0 q hq, h⟩

theorem kummerIso_iff_isSquare_div (a b : ℚ) (ha : a ≠ 0) (hb : b ≠ 0) :
    KummerIso a b ↔ IsSquare (a / b) := by
  rw [kummerIso_iff, isSquare_iff_exists_sq]
  apply exists_congr
  intro q
  rw [div_eq_iff hb, mul_comm (q ^ 2)]
  exact and_iff_right_of_imp fun h hq ↦ ha (by simpa [hq] using h)

/-- Each eligible pair occurs exactly once up to equivariant algebra isomorphism. -/
theorem kummer_exactly_once (t x : ℚ) (ht : DyadicUnit t) (hu : DyadicUnit (1 - t))
    (hx : DyadicUnit x) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ KummerIso x p.2 := by
  simp_rw [kummerIso_iff]
  exact exactly_once t x ht hu hx

/-- Forgetting the Legendre parameter leaves precisely the four indicated forms. -/
theorem kummer_four (x : ℚ) (hx : DyadicUnit x) :
    ∃! a : ℚ, (a = 1 ∨ a = -1 ∨ a = 2 ∨ a = -2) ∧ KummerIso x a := by
  have ht := (parameters (-1)).mpr (Or.inl rfl)
  obtain ⟨⟨t, a⟩, ⟨hm, _, hi⟩, huniq⟩ := kummer_exactly_once (-1) x ht.1 ht.2 hx
  refine ⟨a, ⟨((mem_iff t a).mp hm).2, hi⟩, ?_⟩
  rintro b ⟨hb, hbi⟩
  exact congrArg Prod.snd (huniq (-1, b) ⟨(mem_iff _ _).mpr ⟨Or.inl rfl, hb⟩, rfl, hbi⟩)

namespace AffineMuTwoTorsor

variable {A : Type} [CommRing A] [Algebra DyadicInt A] (P : AffineMuTwoTorsor DyadicInt A)

/-- A rational label on the list refers to a unit in the base ring, and the
isomorphism presenting `P` is required over that ring. -/
def HasDyadicModel (x : ℚ) : Prop :=
  ∃ b : DyadicIntˣ, ((b : DyadicInt) : ℚ) = x ∧ P.HasModel b

/-- The generic fibre detects whether a unit gives a presentation over `ℤ[1/2]`. -/
theorem hasDyadicModel_iff {a : DyadicIntˣ} (ha : P.HasModel a) {x : ℚ} (hx : IntegralUnit x) :
    P.HasDyadicModel x ↔ KummerIso ((a : DyadicInt) : ℚ) x := by
  constructor
  · rintro ⟨b, rfl, hb⟩
    exact ((P.hasModel_iff ha b).mp hb).symm.map dyadicRing.val.toRingHom
  · intro h
    obtain ⟨q, _, hq⟩ := (kummerIso_iff _ _).mp h
    obtain ⟨u, hu⟩ := integralUnit_of_mul_sq ⟨a, rfl⟩ hx hq
    obtain ⟨b, rfl⟩ := hx
    refine ⟨b, rfl, (P.hasModel_iff ha b).mpr (KummerIso.symm ?_)⟩
    exact (kummerIso_iff_unit _ _).mpr ⟨u, Subtype.ext (by
      rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hu, hq])⟩

/-- Each integral parameter and arbitrary affine μ₂-torsor over `ℤ[1/2]` determine
exactly one listed pair, up to isomorphism over `ℤ[1/2]` itself. -/
theorem exactly_once (t : ℚ) (ht : IntegralParameter t) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ P.HasDyadicModel p.2 := by
  let : IsPrincipalIdealRing DyadicInt := dyadicSubalgebra_pid
  obtain ⟨a, ha⟩ := P.exists_model
  obtain ⟨ht₁, ht₂⟩ := (integralParameter_iff t).mp ht
  refine (existsUnique_congr ?_).mp
    (kummer_exactly_once t _ ht₁ ht₂ (dyadicUnit_of_isUnit a a.isUnit))
  intro p
  exact and_congr_right fun hp ↦ and_congr_right fun _ ↦
    (P.hasDyadicModel_iff ha (integral_listed_valid p.1 p.2 hp).2.1).symm

/-- The four torsors for the base ring of Example 5.2. -/
theorem four : ∃! x : ℚ, (x = 1 ∨ x = -1 ∨ x = 2 ∨ x = -2) ∧ P.HasDyadicModel x := by
  have ht := (integral_parameters (-1)).mpr (Or.inl rfl)
  obtain ⟨⟨t, a⟩, ⟨hm, _, hi⟩, huniq⟩ := P.exactly_once (-1) ht
  refine ⟨a, ⟨((mem_iff t a).mp hm).2, hi⟩, ?_⟩
  rintro b ⟨hb, hbi⟩
  exact congrArg Prod.snd (huniq (-1, b) ⟨(mem_iff _ _).mpr ⟨Or.inl rfl, hb⟩, rfl, hbi⟩)

end AffineMuTwoTorsor

/-- Every pair in the list is attained by a point of the integral chart and an actual
faithfully flat μ₂-torsor over the base. -/
theorem kummer_listed_realized (t x : ℚ) (h : (t, x) ∈ representatives) :
    IntegralParameter t ∧ legendreJ t = 1728 ∧
    ∃ a : DyadicIntˣ, ((a : DyadicInt) : ℚ) = x ∧ (kummerTorsor a.isUnit).HasDyadicModel x := by
  obtain ⟨ht, ⟨a, rfl⟩, hj⟩ := integral_listed_valid t x h
  refine ⟨ht, hj, a, rfl, a, rfl, (kummerTorsor_hasModel_iff a.isUnit a).mpr ?_⟩
  exact (kummerIso_iff_unit _ _).mpr ⟨1, by simp⟩

/-! ## Scalar extension and the twelve rational classes with integral models -/

namespace AffineMuTwoTorsor

section BaseChange

variable {R S A B : Type u} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R B] [Algebra S A] [Algebra R A] [IsScalarTower R S A]
  (Q : AffineMuTwoTorsor R B) (P : AffineMuTwoTorsor S A)

/-- The map on coordinate rings realizes scalar extension if restriction along it
induces equivariant bijections on points over every `S`-algebra. -/
def IsScalarExtension : Prop :=
  ∃ i : B →ₐ[R] A, ∀ (T : Type u) [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T],
    Function.Bijective (fun f : A →ₐ[S] T ↦ (f.restrictScalars R).comp i) ∧
    ∀ (u : T) (hu : u ^ 2 = 1) (f : A →ₐ[S] T),
      ((P.act u hu f).restrictScalars R).comp i = Q.act u hu ((f.restrictScalars R).comp i)

private def atRoot {a : R} (e : KummerAlg a ≃ₐ[R] B) {T : Type u} [CommRing T] [Algebra R T]
    (z : T) (hz : z ^ 2 = algebraMap R T a) : B →ₐ[R] T :=
  (QuadraticAlgebra.lift (a := a) (b := 0) ⟨z, by
    rw [← sq, hz, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩).comp e.symm.toAlgHom

private theorem atRoot_apply {a : R} (e : KummerAlg a ≃ₐ[R] B) {T : Type u} [CommRing T]
    [Algebra R T] (z : T) (hz : z ^ 2 = algebraMap R T a) : atRoot e z hz (e ω) = z := by
  simp [atRoot]

private theorem ext_at_root {a : R} (e : KummerAlg a ≃ₐ[R] B) {T : Type u} [CommRing T]
    [Algebra R T] {f g : B →ₐ[R] T} (h : f (e ω) = g (e ω)) : f = g := by
  have he : f.comp e.toAlgHom = g.comp e.toAlgHom := QuadraticAlgebra.algHom_ext h
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := e.surjective x
  exact DFunLike.congr_fun he y

/-- Scalar extension carries a Kummer equation to the equation with the mapped
coefficient. The criterion uses only the universal property on algebra-valued points. -/
theorem isScalarExtension_iff {a : R} (ha : Q.HasModel a) :
    Q.IsScalarExtension P ↔ P.HasModel (algebraMap R S a) := by
  obtain ⟨e, he⟩ := ha
  have act {T : Type u} [CommRing T] [Algebra R T] (u : T) (hu : u ^ 2 = 1) (f : B →ₐ[R] T) :
      Q.act u hu f (e ω) = u * f (e ω) := by
    simpa using DFunLike.congr_fun (he T u hu f) ω
  let Z := KummerAlg (algebraMap R S a)
  have hs {T : Type u} [CommRing T] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
      (f : B →ₐ[R] T) : f (e ω) ^ 2 = algebraMap S T (algebraMap R S a) := by
    rw [← IsScalarTower.algebraMap_apply]
    exact kummer_point_sq (f.comp e.toAlgHom)
  constructor
  · rintro ⟨i, hi⟩
    let k : Z →ₐ[S] A := QuadraticAlgebra.lift ⟨i (e ω), by
      rw [← sq, hs, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩
    have hk : k ω = i (e ω) := by simp [Z, k]
    have hω : (ω : Z) ^ 2 = algebraMap R Z a := kummer_omega_sq _
    -- Lift the universal root to obtain the inverse to `k`.
    obtain ⟨r, hr⟩ := (hi Z).1.2 (atRoot e ω hω)
    have hr' : r (i (e ω)) = ω := (DFunLike.congr_fun hr (e ω)).trans (atRoot_apply e ω hω)
    have hkr : k.comp r = AlgHom.id S A := by
      apply (hi A).1.1
      apply ext_at_root e
      change k (r (i (e ω))) = i (e ω)
      rw [hr', hk]
    have hrk : r.comp k = AlgHom.id S Z := by
      apply QuadraticAlgebra.algHom_ext
      rw [AlgHom.comp_apply, hk, hr']
      rfl
    refine ⟨AlgEquiv.ofAlgHom k r hkr hrk, ?_⟩
    intro T _ _ u hu f
    let : Algebra R T := Algebra.compHom T (algebraMap R S)
    let : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    apply QuadraticAlgebra.algHom_ext
    rw [AlgHom.comp_apply, muTwoAct_omega, AlgHom.comp_apply]
    change P.act u hu f (k ω) = u * f (k ω)
    rw [hk]
    exact (DFunLike.congr_fun ((hi T).2 u hu f) (e ω)).trans (act u hu _)
  · rintro ⟨g, hg⟩
    have hω : g ω ^ 2 = algebraMap R A a := by
      rw [IsScalarTower.algebraMap_apply R S A]
      exact kummer_point_sq g.toAlgHom
    let i := atRoot e (g ω) hω
    have hi : i (e ω) = g ω := atRoot_apply _ _ _
    refine ⟨i, ?_⟩
    intro T _ _ _ _
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro f f' h
      apply ext_at_root g
      rw [← hi]
      exact DFunLike.congr_fun h (e ω)
    · intro f
      refine ⟨atRoot g (f (e ω)) (hs f), ext_at_root e ?_⟩
      change atRoot g (f (e ω)) (hs f) (i (e ω)) = f (e ω)
      rw [hi, atRoot_apply]
    · intro u hu f
      apply ext_at_root e
      rw [act]
      change P.act u hu f (i (e ω)) = u * f (i (e ω))
      rw [hi]
      simpa using DFunLike.congr_fun (hg T u hu f) ω

end BaseChange

section Extension

variable (R : Type u) {S A : Type u} [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra S A] (P : AffineMuTwoTorsor S A)

/-- A model over the base, without any choice of equation or generator. -/
def ExtendsFrom : Prop :=
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (Q : AffineMuTwoTorsor R B),
    Q.IsScalarExtension P

/-- Over a PID, existence of a model is equivalent to existence of a Kummer
presentation with coefficient coming from a unit of the base. -/
theorem extendsFrom_iff [IsDomain R] [IsPrincipalIdealRing R] :
    P.ExtendsFrom R ↔ ∃ a : Rˣ, P.HasModel (algebraMap R S a) := by
  let : Algebra R A := Algebra.compHom A (algebraMap R S)
  let : IsScalarTower R S A := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  constructor
  · rintro ⟨B, _, _, Q, h⟩
    obtain ⟨a, ha⟩ := Q.exists_model
    exact ⟨a, (Q.isScalarExtension_iff P ha).mp h⟩
  · rintro ⟨a, ha⟩
    have h : (kummerTorsor a.isUnit).HasModel a :=
      (kummerTorsor_hasModel_iff a.isUnit a).mpr ((kummerIso_iff_unit _ _).mpr ⟨1, by simp⟩)
    exact ⟨_, inferInstance, inferInstance, kummerTorsor a.isUnit,
      ((kummerTorsor a.isUnit).isScalarExtension_iff P h).mpr ha⟩

end Extension

section GenericFiber

variable {A : Type} [CommRing A] [Algebra ℚ A] (P : AffineMuTwoTorsor ℚ A)

/-- Extension of a rational affine torsor to the dyadic base. -/
abbrev Extends : Prop := P.ExtendsFrom DyadicInt

theorem extends_iff : P.Extends ↔ ∃ a : DyadicIntˣ, P.HasModel ((a : DyadicInt) : ℚ) := by
  let : IsPrincipalIdealRing DyadicInt := dyadicSubalgebra_pid
  exact P.extendsFrom_iff DyadicInt

/-- An arbitrary rational affine torsor paired with a parameter extends to the
integral base exactly when it is represented by a unique entry up to rational isomorphism. -/
theorem generic_exactly_once (t : ℚ) :
    IntegralParameter t ∧ P.Extends ↔
      ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ P.HasModel p.2 := by
  rw [P.extends_iff]
  constructor
  · rintro ⟨ht, a, ha⟩
    obtain ⟨ht₁, ht₂⟩ := (integralParameter_iff t).mp ht
    refine (existsUnique_congr ?_).mp
      (kummer_exactly_once t _ ht₁ ht₂ (dyadicUnit_of_isUnit a a.isUnit))
    intro p
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
      (Iff.intro KummerIso.symm KummerIso.symm).trans (P.hasModel_iff ha p.2).symm
  · rintro ⟨p, ⟨hp, rfl, h⟩, _⟩
    obtain ⟨ht, ⟨a, ha⟩, _⟩ := integral_listed_valid p.1 p.2 hp
    exact ⟨ht, a, by rw [ha]; exact h⟩

end GenericFiber

end AffineMuTwoTorsor

/-- Example 5.2 in terms of affine torsors. Each entry is an actual extending
rational torsor and the enumeration is exact up to rational equivariant isomorphism. -/
theorem affine_twelve_classes :
    representatives.length = 12 ∧ representatives.Nodup ∧
    (∀ p ∈ representatives, IntegralParameter p.1 ∧ legendreJ p.1 = 1728 ∧
      ∃ h : IsUnit p.2, (kummerTorsor h).Extends) ∧
    ∀ {A : Type} [CommRing A] [Algebra ℚ A] (P : AffineMuTwoTorsor ℚ A) (t : ℚ),
      IntegralParameter t ∧ P.Extends ↔
        ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ P.HasModel p.2 := by
  refine ⟨list_check.1, list_check.2, ?_, fun P ↦ P.generic_exactly_once⟩
  intro p hp
  obtain ⟨ht, hu, hj⟩ := integral_listed_valid p.1 p.2 hp
  have h := isUnit_iff_ne_zero.mpr hu.ne_zero
  obtain ⟨a, ha⟩ := hu
  refine ⟨ht, hj, h, (kummerTorsor h).extends_iff.mpr ⟨a, ?_⟩⟩
  rw [ha, kummerTorsor_hasModel_iff, kummerIso_iff_unit]
  exact ⟨1, by simp⟩

end Q478.Twelve
