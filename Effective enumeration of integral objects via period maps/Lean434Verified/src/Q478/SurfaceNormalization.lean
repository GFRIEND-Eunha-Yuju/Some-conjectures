import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Polynomial.IsIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The nonnormal affine surface of §7

`d` stands for `u - 3`. Both quadratic algebras come with the explicit basis `1, ω`.
The image of `z ↦ d * (2*t - 1)` is the order whose `t`-coefficient is divisible by `2*d`.
-/

noncomputable section

namespace Q478.Branch.Surface

open Polynomial
open scoped QuadraticAlgebra

section Order

variable {B : Type*} [CommRing B] (s d : B)

/-- The quadratic algebra with `t² - t + s = 0`. -/
abbrev Cover := QuadraticAlgebra B (-s) 1

/-- The quadratic algebra with `z² = d² (1 - 4s)`. -/
abbrev Equation := QuadraticAlgebra B (d ^ 2 * (1 - 4 * s)) 0

def t : Cover s := ω

theorem t_relation : t s * (1 - t s) = algebraMap B (Cover s) s := by
  ext <;> simp [t]

/-- The parametrization on rings, in the bases `1,z` and `1,t`. -/
def param : Equation s d →ₐ[B] Cover s :=
  QuadraticAlgebra.lift ⟨⟨-d, 2 * d⟩, by ext <;> simp <;> ring⟩

theorem param_z : param s d ω = algebraMap B (Cover s) d * (2 * t s - 1) := by
  ext <;> simp [param, t]
  ring

theorem param_apply (x : Equation s d) :
    param s d x = ⟨x.re - d * x.im, 2 * d * x.im⟩ := by
  ext <;> simp [param] <;> ring

theorem param_injective [IsDomain B] (hd : 2 * d ≠ 0) : Function.Injective (param s d) := by
  intro x y h
  rw [param_apply, param_apply] at h
  have hi : x.im = y.im := mul_left_cancel₀ hd (congrArg QuadraticAlgebra.im h)
  have hr : x.re - d * x.im = y.re - d * y.im := congrArg QuadraticAlgebra.re h
  rw [hi] at hr
  exact QuadraticAlgebra.ext (sub_left_inj.mp hr) hi

/-- The coordinate ring inside the parametrizing ring. -/
def order : Subalgebra B (Cover s) := (param s d).range

theorem mem_order (x : Cover s) : x ∈ order s d ↔ 2 * d ∣ x.im := by
  constructor
  · rintro ⟨y, rfl⟩
    change 2 * d ∣ (param s d y).im
    rw [param_apply]
    exact ⟨y.im, rfl⟩
  · rintro ⟨b, hb⟩
    refine ⟨⟨x.re + d * b, b⟩, ?_⟩
    change param s d ⟨x.re + d * b, b⟩ = x
    rw [param_apply]
    exact QuadraticAlgebra.ext (add_sub_cancel_right _ _) hb.symm

theorem t_not_mem (hd : ¬ IsUnit d) : t s ∉ order s d := by
  intro h
  have h' : 2 * d ∣ (1 : B) := (mem_order s d _).mp h
  exact hd (isUnit_of_dvd_one ((dvd_mul_left d 2).trans h'))

theorem clear_denominator (x : Cover s) :
    algebraMap B (Cover s) (2 * d) * x ∈ order s d := by
  rw [mem_order]
  simp

/-- The conductor is precisely `(2*d)Y`. Testing the products with `1` and `t` suffices. -/
theorem conductor_iff (x : Cover s) :
    (∀ y, x * y ∈ order s d) ↔ algebraMap B (Cover s) (2 * d) ∣ x := by
  constructor
  · intro h
    have hi : 2 * d ∣ x.im := (mem_order s d x).mp (by simpa using h 1)
    have ht : 2 * d ∣ x.re + x.im := by
      simpa [t] using (mem_order s d _).mp (h (t s))
    have hr : 2 * d ∣ x.re := by simpa using dvd_sub ht hi
    obtain ⟨r, hr⟩ := hr
    obtain ⟨i, hi⟩ := hi
    refine ⟨⟨r, i⟩, ?_⟩
    ext <;> simp [hr, hi]
  · rintro ⟨y, rfl⟩ z
    rw [mul_assoc]
    exact clear_denominator s d _

/-- Adjoining the missing element to the image generates the entire cover. -/
theorem adjoin_t : Algebra.adjoin (order s d) {t s} = ⊤ := by
  let A := Algebra.adjoin (order s d) {t s}
  have hc (b : B) : algebraMap B (Cover s) b ∈ A :=
    A.algebraMap_mem (algebraMap B (order s d) b)
  apply Algebra.eq_top_iff.mpr
  intro x
  have hx : x = algebraMap B (Cover s) x.re + algebraMap B (Cover s) x.im * t s := by
    ext <;> simp [t]
  rw [hx]
  exact A.add_mem (hc _) (A.mul_mem (hc _) (Algebra.self_mem_adjoin_singleton _ _))

theorem finite_order : Module.Finite (order s d) (Cover s) :=
  Module.Finite.of_restrictScalars_finite B _ _

theorem t_integral : IsIntegral (order s d) (t s) := by
  have := finite_order s d
  exact Algebra.IsIntegral.isIntegral _

/-- The quotient in §7, with the class of `X` representing `z`. -/
abbrev Hypersurface := AdjoinRoot (X ^ 2 - C (d ^ 2 * (1 - 4 * s)))

private def rootEquiv (a : B) :
    AdjoinRoot (X ^ 2 - C a) ≃ₐ[B] QuadraticAlgebra B a 0 := by
  let p : B[X] := X ^ 2 - C a
  let q : QuadraticAlgebra B a 0 := ω
  have hq : p.eval₂ (Algebra.ofId B (QuadraticAlgebra B a 0)) q = 0 := by
    change p.eval₂ (algebraMap B _) q = 0
    simp [p, q, eval₂_pow, QuadraticAlgebra.omega_pow_two_eq_add,
      Algebra.algebraMap_eq_smul_one]
  have hr : AdjoinRoot.root p * AdjoinRoot.root p =
      a • (1 : AdjoinRoot p) + (0 : B) • AdjoinRoot.root p := by
    have h := AdjoinRoot.eval₂_root p
    rw [show p = X ^ 2 - C a from rfl, eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
    rw [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one, AdjoinRoot.algebraMap_eq,
      ← sq]
    exact sub_eq_zero.mp h
  let f := AdjoinRoot.liftAlgHom p (Algebra.ofId B _) q hq
  let g : QuadraticAlgebra B a 0 →ₐ[B] AdjoinRoot p :=
    QuadraticAlgebra.lift ⟨AdjoinRoot.root p, hr⟩
  have hf : f (AdjoinRoot.root p) = q := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hg : g q = AdjoinRoot.root p := by simp [q, g]
  refine AlgEquiv.ofAlgHom f g (QuadraticAlgebra.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)
  · change f (g q) = q
    rw [hg, hf]
  · change g (f (AdjoinRoot.root p)) = AdjoinRoot.root p
    rw [hf, hg]

/-- No further relations are introduced by parametrizing the hypersurface. -/
def presentation [IsDomain B] (hd : 2 * d ≠ 0) : Hypersurface s d ≃ₐ[B] order s d :=
  (rootEquiv (d ^ 2 * (1 - 4 * s))).trans (AlgEquiv.ofInjective _ (param_injective s d hd))

/-- The pullback on the original hypersurface quotient. -/
def pullback : Hypersurface s d →ₐ[B] Cover s :=
  (param s d).comp (rootEquiv (d ^ 2 * (1 - 4 * s))).toAlgHom

theorem pullback_z :
    pullback s d (AdjoinRoot.root _) = algebraMap B (Cover s) d * (2 * t s - 1) := by
  have h (a : B) : rootEquiv a (AdjoinRoot.root _) = ω := by
    simp only [rootEquiv, AlgEquiv.ofAlgHom_apply, AdjoinRoot.liftAlgHom_root]
  rw [pullback, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h, param_z]

theorem pullback_apply [IsDomain B] (hd : 2 * d ≠ 0) (x : Hypersurface s d) :
    pullback s d x = (presentation s d hd x : Cover s) := rfl

theorem pullback_injective [IsDomain B] (hd : 2 * d ≠ 0) :
    Function.Injective (pullback s d) :=
  (param_injective s d hd).comp (rootEquiv (d ^ 2 * (1 - 4 * s))).injective

/-- In the original quotient the conductor is the ideal `(d, z)` of the blowup center. -/
theorem conductor_ideal [IsDomain B] (hd : 2 * d ≠ 0) (h2 : IsUnit (2 : B))
    (x : Hypersurface s d) :
    (∀ y, pullback s d x * y ∈ order s d) ↔
      x ∈ Ideal.span {algebraMap B (Hypersurface s d) d, AdjoinRoot.root _} := by
  rw [conductor_iff, Ideal.mem_span_pair]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨algebraMap B _ (2 * y.re + y.im), algebraMap B _ y.im, ?_⟩
    apply pullback_injective s d hd
    simp only [map_add (pullback s d), map_mul (pullback s d), AlgHom.commutes, pullback_z, hy]
    ext <;> simp [t] <;> ring
  · rintro ⟨a, b, rfl⟩
    rw [map_mul (algebraMap B (Cover s)), (h2.map (algebraMap B (Cover s))).mul_left_dvd,
      map_add (pullback s d), map_mul (pullback s d), map_mul (pullback s d),
      AlgHom.commutes, pullback_z]
    exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

/-- The map on the principal open `d ≠ 0` is an isomorphism. -/
theorem away_bijective [IsDomain B] (hd : 2 * d ≠ 0) (h2 : IsUnit (2 : B)) :
    Function.Bijective (Localization.awayMap (pullback s d).toRingHom
      (algebraMap B (Hypersurface s d) d)) := by
  constructor
  · rw [Localization.awayMap_injective_iff]
    intro x hx
    have hx' : x = 0 := pullback_injective s d hd (hx.trans (map_zero (pullback s d)).symm)
    exact ⟨0, by rw [hx', mul_zero]⟩
  · rw [Localization.awayMap_surjective_iff]
    intro y
    have hy : algebraMap B (Cover s) d * y ∈ order s d := by
      rw [mem_order, h2.mul_left_dvd]
      simp
    obtain ⟨x, hx⟩ := (presentation s d hd).surjective ⟨_, hy⟩
    refine ⟨x, 1, ?_⟩
    change pullback s d x = pullback s d (algebraMap B _ d) ^ 1 * y
    rw [pow_one, AlgHom.commutes, pullback_apply s d hd, hx]

theorem adjoin_w (h2 : IsUnit (2 : B)) :
    Algebra.adjoin (order s d) {2 * t s - 1} = ⊤ := by
  let A := Algebra.adjoin (order s d) {2 * t s - 1}
  obtain ⟨r, hr⟩ := h2.exists_right_inv
  have hi : algebraMap B (Cover s) r ∈ A := A.algebraMap_mem (algebraMap B (order s d) r)
  have he : algebraMap B (Cover s) r * 2 = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (algebraMap B (Cover s)) ((mul_comm r 2).trans hr)
  have hw : 2 * t s - 1 ∈ A := Algebra.self_mem_adjoin_singleton _ _
  have ht := A.mul_mem hi (A.add_mem hw A.one_mem)
  rw [sub_add_cancel, ← mul_assoc, he, one_mul] at ht
  apply top_unique
  rw [← adjoin_t s d]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)

/-- Inside the common fraction field, the `d`-chart obtained by adjoining `z/d`
is the entire normalization. -/
theorem blowup_chart [IsDomain (Cover s)] (hd : d ≠ 0) (h2 : IsUnit (2 : B)) :
    let i := IsScalarTower.toAlgHom (order s d) (Cover s) (FractionRing (Cover s))
    Algebra.adjoin (order s d)
      {i (pullback s d (AdjoinRoot.root _)) / i (algebraMap B (Cover s) d)} = i.range := by
  intro i
  have ha : algebraMap B (Cover s) d ≠ 0 := fun h ↦ hd (congrArg QuadraticAlgebra.re h)
  have hi : i (algebraMap B (Cover s) d) ≠ 0 :=
    (map_ne_zero_iff i (IsFractionRing.injective (Cover s) (FractionRing (Cover s)))).mpr ha
  rw [pullback_z, map_mul, mul_div_cancel_left₀ _ hi, ← AlgHom.map_adjoin_singleton,
    adjoin_w s d h2, Algebra.map_top]

/-- The two rings have the same fraction field. The same denominator clears all elements. -/
theorem common_fraction [IsDomain (Cover s)] (hd : 2 * d ≠ 0) :
    IsFractionRing (order s d) (FractionRing (Cover s)) := by
  let a := algebraMap B (Cover s) (2 * d)
  have ha : a ≠ 0 := fun h ↦ hd (congrArg QuadraticAlgebra.re h)
  let i := algebraMap (Cover s) (FractionRing (Cover s))
  have hi : i a ≠ 0 := (map_ne_zero_iff i (IsFractionRing.injective _ _)).mpr ha
  apply IsFractionRing.of_field
  intro z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (Cover s) z
  refine ⟨⟨a * x, clear_denominator s d x⟩, ⟨a * y, clear_denominator s d y⟩, ?_⟩
  change i x / i y = i (a * x) / i (a * y)
  rw [map_mul, map_mul, mul_div_mul_left _ _ hi]

theorem missing_integral [IsDomain (Cover s)] (hd : ¬ IsUnit d) :
    let K := FractionRing (Cover s)
    let τ := algebraMap (Cover s) K (t s)
    IsIntegral (order s d) τ ∧ τ ∉ Set.range (algebraMap (order s d) K) := by
  refine ⟨(t_integral s d).map (IsScalarTower.toAlgHom (order s d) (Cover s) _), ?_⟩
  rintro ⟨x, hx⟩
  have he : (x : Cover s) = t s :=
    IsFractionRing.injective (Cover s) (FractionRing (Cover s)) hx
  exact t_not_mem s d hd (he ▸ x.property)

theorem not_integrallyClosed [IsDomain (Cover s)] (hne : 2 * d ≠ 0) (hd : ¬ IsUnit d) :
    ¬ IsIntegrallyClosed (order s d) := by
  have := common_fraction s d hne
  intro h
  exact (missing_integral s d hd).2
    (IsIntegrallyClosed.algebraMap_eq_of_integral (missing_integral s d hd).1)

theorem normalization [IsDomain (Cover s)] [IsIntegrallyClosed (Cover s)] :
    IsIntegralClosure (Cover s) (order s d) (FractionRing (Cover s)) := by
  have := finite_order s d
  exact IsIntegralClosure.of_isIntegrallyClosed _ _ _

end Order

section ParametrizingRing

/-- Evaluation of a quadratic algebra along a change of coefficient ring. -/
private def evalCover {B A : Type*} [CommRing B] [CommRing A] (s : B) (f : B →+* A)
    (r : A) (h : r * (1 - r) = f s) : Cover s →+* A := by
  letI := f.toAlgebra
  have he : r * r = (-s) • (1 : A) + (1 : B) • r := by
    change r * r = f (-s) * 1 + f 1 * r
    rw [map_neg, map_one, ← h]
    ring
  exact (QuadraticAlgebra.lift ⟨r, he⟩ : Cover s →ₐ[B] A).toRingHom

private theorem evalCover_apply {B A : Type*} [CommRing B] [CommRing A] (s : B)
    (f : B →+* A) (r : A) (h : r * (1 - r) = f s) (x : Cover s) :
    evalCover s f r h x = f x.re + f x.im * r := by
  change f x.re * 1 + f x.im * r = _
  rw [mul_one]

variable (D : Type*) [CommRing D]

/-- `D[s,s⁻¹]`, with the other coordinate already included in `D`. -/
abbrev Base := Localization.Away (X : D[X])

/-- `D[t,t⁻¹,(t-1)⁻¹]` obtained by inverting `t(1-t)`. -/
abbrev Punctured := Localization.Away (X * (1 - X) : D[X])

def sCoord : Base D := algebraMap D[X] (Base D) X

def tCoord : Punctured D := algebraMap D[X] (Punctured D) X

private def substitute : Base D →+* Punctured D :=
  IsLocalization.Away.lift (X : D[X])
    (g := eval₂RingHom ((algebraMap D[X] (Punctured D)).comp C) (tCoord D * (1 - tCoord D)))
    (by
      rw [coe_eval₂RingHom, eval₂_X]
      have h := IsLocalization.Away.algebraMap_isUnit (S := Punctured D) (X * (1 - X) : D[X])
      rw [map_mul, map_sub, map_one] at h
      exact h)

private theorem substitute_C (r : D) :
    substitute D (algebraMap D[X] (Base D) (C r)) = algebraMap D[X] (Punctured D) (C r) := by
  rw [substitute, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_C]
  rfl

private theorem substitute_X :
    substitute D (sCoord D) = tCoord D * (1 - tCoord D) := by
  rw [substitute, sCoord, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_X]

private def toOpen : Cover (sCoord D) →+* Punctured D :=
  evalCover (sCoord D) (substitute D) (tCoord D) (substitute_X D).symm

private theorem toOpen_scalar (b : Base D) :
    toOpen D (algebraMap (Base D) (Cover (sCoord D)) b) = substitute D b := by
  rw [toOpen, evalCover_apply]
  simp

private theorem toOpen_t : toOpen D (t (sCoord D)) = tCoord D := by
  rw [toOpen, evalCover_apply]
  simp [t]

private def fromOpen : Punctured D →+* Cover (sCoord D) :=
  IsLocalization.Away.lift (X * (1 - X) : D[X])
    (g := eval₂RingHom ((algebraMap (Base D) (Cover (sCoord D))).comp
      ((algebraMap D[X] (Base D)).comp C)) (t (sCoord D)))
    (by
      rw [map_mul, map_sub, map_one, coe_eval₂RingHom, eval₂_X, t_relation]
      exact (IsLocalization.Away.algebraMap_isUnit (S := Base D) (X : D[X])).map _)

private theorem fromOpen_C (r : D) :
    fromOpen D (algebraMap D[X] (Punctured D) (C r)) =
      algebraMap (Base D) (Cover (sCoord D)) (algebraMap D[X] (Base D) (C r)) := by
  rw [fromOpen, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_C]
  rfl

private theorem fromOpen_t : fromOpen D (tCoord D) = t (sCoord D) := by
  rw [fromOpen, tCoord, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_X]

private theorem fromOpen_substitute (b : Base D) :
    fromOpen D (substitute D b) = algebraMap (Base D) (Cover (sCoord D)) b := by
  suffices (fromOpen D).comp (substitute D) = algebraMap (Base D) (Cover (sCoord D)) from
    DFunLike.congr_fun this b
  apply IsLocalization.ringHom_ext (.powers (X : D[X]))
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, substitute_C, fromOpen_C]
  · change fromOpen D (substitute D (sCoord D)) = _
    rw [substitute_X, map_mul, map_sub, map_one, fromOpen_t, t_relation]
    rfl

/-- The quadratic cover is exactly the polynomial localization in the paper. -/
def coverEquiv : Cover (sCoord D) ≃+* Punctured D := by
  refine RingEquiv.ofRingHom (toOpen D) (fromOpen D) ?_ ?_
  · apply IsLocalization.ringHom_ext (.powers (X * (1 - X) : D[X]))
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, fromOpen_C, toOpen_scalar, substitute_C, RingHom.id_apply]
    · change toOpen D (fromOpen D (tCoord D)) = tCoord D
      rw [fromOpen_t, toOpen_t]
  · apply RingHom.ext
    intro x
    change fromOpen D (toOpen D x) = x
    rw [toOpen, evalCover_apply, map_add, map_mul, fromOpen_substitute, fromOpen_substitute,
      fromOpen_t]
    ext <;> simp [t]

theorem coverEquiv_t : coverEquiv D (t (sCoord D)) = tCoord D := toOpen_t D

theorem coverEquiv_s :
    coverEquiv D (algebraMap (Base D) (Cover (sCoord D)) (sCoord D)) =
      tCoord D * (1 - tCoord D) := (toOpen_scalar D _).trans (substitute_X D)

variable [IsDomain D]

private theorem punctured_ne : (X * (1 - X) : D[X]) ≠ 0 := by
  refine mul_ne_zero X_ne_zero ?_
  intro h
  have he := congrArg (eval (0 : D)) h
  simp at he

theorem cover_domain : IsDomain (Cover (sCoord D)) := by
  have : IsDomain (Punctured D) := Localization.Away.isDomain (punctured_ne D)
  exact (coverEquiv D).injective.isDomain (coverEquiv D)

theorem cover_normal [IsIntegrallyClosed D] : IsIntegrallyClosed (Cover (sCoord D)) := by
  have : IsIntegrallyClosed (Punctured D) := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (punctured_ne D))
  exact IsIntegrallyClosed.of_equiv (coverEquiv D).symm

end ParametrizingRing

section Surface

variable (R : Type*) [CommRing R]

/-- `R[s,s⁻¹,u,u⁻¹,(u-1)⁻¹]`. -/
abbrev Coeff := Base (Punctured R)

def uCoord : Coeff R := algebraMap (Punctured R)[X] (Coeff R) (C (tCoord R))

/-- The original quotient ring of the surface `X`. -/
abbrev XRing := Hypersurface (sCoord (Punctured R)) (uCoord R - 3)

/-- Its realization as a subring of the parametrizing ring. -/
abbrev ImageRing := order (sCoord (Punctured R)) (uCoord R - 3)

/-- The quadratic presentation of `Y`. See `coverEquiv (Punctured R)`. -/
abbrev YRing := Cover (sCoord (Punctured R))

/-- `s = 1, u = 3` is a specialization of the localized coefficient ring. -/
theorem d_nonunit [Nontrivial R] (h6 : IsUnit (6 : R)) : ¬ IsUnit (uCoord R - 3) := by
  let f : Coeff R →+* Punctured R := IsLocalization.Away.lift (X : (Punctured R)[X])
    (g := evalRingHom 1) (by simp)
  let g : Punctured R →+* R := IsLocalization.Away.lift (X * (1 - X) : R[X])
    (g := evalRingHom 3) (by
      simp only [coe_evalRingHom, eval_mul, eval_X, eval_sub, eval_one]
      rw [show (3 : R) * (1 - 3) = -6 by ring]
      exact h6.neg)
  intro hd
  have h := (hd.map f).map g
  have hu : g (f (uCoord R)) = 3 := by
    simp [uCoord, f, g, tCoord, IsLocalization.Away.lift_eq]
  rw [map_sub, map_sub, hu, map_ofNat, map_ofNat, sub_self] at h
  exact not_isUnit_zero h

variable [IsDomain R]

private theorem punctured_domain : IsDomain (Punctured R) :=
  Localization.Away.isDomain (punctured_ne R)

private theorem coeff_domain : IsDomain (Coeff R) := by
  have := punctured_domain R
  exact Localization.Away.isDomain X_ne_zero

theorem d_ne_zero : uCoord R - 3 ≠ 0 := by
  have := punctured_domain R
  have hu : tCoord R ≠ 3 := by
    intro h
    apply X_ne_C (3 : R)
    apply IsLocalization.injective (Punctured R)
      (powers_le_nonZeroDivisors_of_noZeroDivisors (punctured_ne R))
    simpa only [tCoord, map_ofNat] using h
  apply sub_ne_zero.mpr
  intro h
  apply hu
  apply C_injective
  apply IsLocalization.injective (Coeff R)
    (powers_le_nonZeroDivisors_of_noZeroDivisors (X_ne_zero : (X : (Punctured R)[X]) ≠ 0))
  simpa only [uCoord, map_ofNat] using h

omit [IsDomain R] in
theorem two_unit (h6 : IsUnit (6 : R)) : IsUnit (2 : Coeff R) := by
  have h2 : IsUnit (2 : R) := isUnit_of_dvd_unit ⟨3, by ring⟩ h6
  let i : R →+* Punctured R := (algebraMap R[X] (Punctured R)).comp C
  let j : Punctured R →+* Coeff R := (algebraMap (Punctured R)[X] (Coeff R)).comp C
  simpa only [map_ofNat] using (h2.map i).map j

theorem two_d_ne (h6 : IsUnit (6 : R)) : 2 * (uCoord R - 3) ≠ 0 := by
  have := coeff_domain R
  exact mul_ne_zero (two_unit R h6).ne_zero (d_ne_zero R)

/-- The normalization map is an isomorphism after inverting `u - 3`. -/
theorem away_u_three (h6 : IsUnit (6 : R)) :
    Function.Bijective (Localization.awayMap
      (pullback (sCoord (Punctured R)) (uCoord R - 3)).toRingHom
      (algebraMap (Coeff R) (XRing R) (uCoord R - 3))) := by
  have := coeff_domain R
  exact away_bijective _ _ (two_d_ne R h6) (two_unit R h6)

/-- Identification of the original quotient with the embedded coordinate ring. -/
def surfaceEquiv (h6 : IsUnit (6 : R)) : XRing R ≃ₐ[Coeff R] ImageRing R := by
  letI := coeff_domain R
  exact presentation _ _ (two_d_ne R h6)

/-- Nonnormality already holds over any domain in which 6 is invertible. -/
theorem quotient_nonnormal (h6 : IsUnit (6 : R)) : ¬ IsIntegrallyClosed (XRing R) := by
  have := punctured_domain R
  have := cover_domain (Punctured R)
  intro h
  exact not_integrallyClosed _ _ (two_d_ne R h6) (d_nonunit R h6)
    (IsIntegrallyClosed.of_equiv (surfaceEquiv R h6).toRingEquiv)

/-- Ring-theoretic statements of the finite normalization and the missing element. -/
structure SurfaceFacts : Prop where
  domain : IsDomain (XRing R)
  nonnormal : ¬ IsIntegrallyClosed (XRing R)
  normalDomain : IsDomain (YRing R)
  normal : IsIntegrallyClosed (YRing R)
  generated : Algebra.adjoin (ImageRing R) {t (sCoord (Punctured R))} = ⊤
  finite : Module.Finite (ImageRing R) (YRing R)
  birational : IsFractionRing (ImageRing R) (FractionRing (YRing R))
  closure : IsIntegralClosure (YRing R) (ImageRing R) (FractionRing (YRing R))
  missing : let K := FractionRing (YRing R)
            let τ := algebraMap (YRing R) K (t (sCoord (Punctured R)))
            IsIntegral (ImageRing R) τ ∧ τ ∉ Set.range (algebraMap (ImageRing R) K)

theorem surface_normalization [IsIntegrallyClosed R] (h6 : IsUnit (6 : R)) :
    SurfaceFacts R := by
  have := punctured_domain R
  have : IsIntegrallyClosed (Punctured R) := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (punctured_ne R))
  have hY := cover_domain (Punctured R)
  have hN := cover_normal (Punctured R)
  exact ⟨(surfaceEquiv R h6).injective.isDomain (surfaceEquiv R h6),
    quotient_nonnormal R h6, hY, hN, adjoin_t _ _, finite_order _ _,
    common_fraction _ _ (two_d_ne R h6),
    normalization _ _, missing_integral _ _ (d_nonunit R h6)⟩

end Surface

/-- The arithmetic ground ring `ℤ[1/6]`. -/
abbrev Sixth := Localization.Away (6 : ℤ)

/-- The affine surface of §7 over `ℤ[1/6]`, with no hypotheses left on the rings. -/
theorem section_seven : SurfaceFacts Sixth := by
  have h6 : (6 : ℤ) ≠ 0 := by norm_num
  have : IsDomain Sixth := Localization.Away.isDomain h6
  have : IsIntegrallyClosed Sixth := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors h6)
  apply surface_normalization
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Sixth) (6 : ℤ)

/-- The same result for the concrete subring used in `Q478.BranchIntegral`. -/
theorem section_seven_subring :
    SurfaceFacts ↥(Subring.closure ({1 / 6} : Set ℚ)) := by
  let S := Subring.closure ({1 / 6} : Set ℚ)
  have h6 : IsUnit (6 : S) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨1 / 6, Subring.subset_closure (Set.mem_singleton _)⟩, ?_⟩
    apply Subtype.ext
    change S.subtype (6 : S) * (1 / 6) = (1 : ℚ)
    rw [map_ofNat]
    norm_num
  let f : Sixth →+* S := IsLocalization.Away.lift (6 : ℤ)
    (g := algebraMap ℤ S) (by simpa using h6)
  have hi : Function.Injective f := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (.powers (6 : ℤ))]
    intro x y
    have inj := IsLocalization.injective Sixth
      (powers_le_nonZeroDivisors_of_noZeroDivisors (show (6 : ℤ) ≠ 0 by norm_num))
    have hinj : Function.Injective (algebraMap ℤ S) := Int.cast_injective
    simp only [inj.eq_iff, f, IsLocalization.Away.lift_eq, hinj.eq_iff]
  have hs : Function.Surjective f := by
    have h : S ≤ (S.subtype.comp f).range := by
      apply Subring.closure_le.mpr
      apply Set.singleton_subset_iff.mpr
      refine ⟨IsLocalization.Away.invSelf (6 : ℤ), ?_⟩
      have hm := congrArg (S.subtype.comp f)
        (IsLocalization.Away.mul_invSelf (S := Sixth) (6 : ℤ))
      rw [map_mul, map_ofNat, map_ofNat, map_one] at hm
      apply mul_left_cancel₀ (show (6 : ℚ) ≠ 0 by norm_num)
      rw [hm]
      norm_num
    intro x
    obtain ⟨y, hy⟩ := h x.property
    exact ⟨y, Subtype.ext hy⟩
  have : IsIntegrallyClosed Sixth := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (show (6 : ℤ) ≠ 0 by norm_num))
  have : IsIntegrallyClosed S := IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f ⟨hi, hs⟩)
  exact surface_normalization S h6

end Q478.Branch.Surface
