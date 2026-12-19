import Q478.SurfaceNormalization
import Q478.BranchCoord
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# The singular curve and the crossing of §7

All ideals live in the localized coordinate rings of `SurfaceNormalization`.  We take
formal partial derivatives before restriction to the hypersurface.  The reduced
Jacobian locus is a Laurent line and its inverse image in the normalization is a
punctured line.  We study the normalization on ring-valued points of these opens.
-/

noncomputable section

namespace Q478.Branch.Surface.Crossing

open Polynomial

section Opens

variable {D A : Type*} [CommRing D] [CommRing A]

def baseConst (D : Type*) [CommRing D] : D →+* Base D :=
  (algebraMap D[X] (Base D)).comp C

def punctConst (D : Type*) [CommRing D] : D →+* Punctured D :=
  (algebraMap D[X] (Punctured D)).comp C

theorem s_unit (D : Type*) [CommRing D] : IsUnit (sCoord D) :=
  IsLocalization.Away.algebraMap_isUnit (S := Base D) (X : D[X])

theorem t_unit (D : Type*) [CommRing D] : IsUnit (tCoord D * (1 - tCoord D)) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Punctured D) (X * (1 - X) : D[X])
  rw [map_mul, map_sub, map_one] at h
  exact h

def atBase (f : D →+* A) (s : A) (hs : IsUnit s) : Base D →+* A :=
  IsLocalization.Away.lift (X : D[X]) (g := eval₂RingHom f s) (by simpa using hs)

def atPunct (f : D →+* A) (u : A) (hu : IsUnit (u * (1 - u))) : Punctured D →+* A :=
  IsLocalization.Away.lift (X * (1 - X) : D[X]) (g := eval₂RingHom f u) (by
    rw [map_mul, map_sub, map_one, coe_eval₂RingHom, eval₂_X]
    exact hu)

@[simp] theorem atBase_const (f : D →+* A) (s : A) (hs : IsUnit s) (r : D) :
    atBase f s hs (baseConst D r) = f r := by
  rw [atBase, baseConst, RingHom.comp_apply, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_C]

@[simp] theorem atBase_s (f : D →+* A) (s : A) (hs : IsUnit s) :
    atBase f s hs (sCoord D) = s := by
  rw [atBase, sCoord, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_X]

@[simp] theorem atPunct_const (f : D →+* A) (u : A) (hu : IsUnit (u * (1 - u))) (r : D) :
    atPunct f u hu (punctConst D r) = f r := by
  rw [atPunct, punctConst, RingHom.comp_apply, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_C]

@[simp] theorem atPunct_t (f : D →+* A) (u : A) (hu : IsUnit (u * (1 - u))) :
    atPunct f u hu (tCoord D) = u := by
  rw [atPunct, tCoord, IsLocalization.Away.lift_eq, coe_eval₂RingHom, eval₂_X]

theorem base_ext {f g : Base D →+* A} (h : ∀ r, f (baseConst D r) = g (baseConst D r))
    (hs : f (sCoord D) = g (sCoord D)) : f = g := by
  apply IsLocalization.ringHom_ext (.powers (X : D[X]))
  exact Polynomial.ringHom_ext h hs

theorem punct_ext {f g : Punctured D →+* A}
    (h : ∀ r, f (punctConst D r) = g (punctConst D r))
    (ht : f (tCoord D) = g (tCoord D)) : f = g := by
  apply IsLocalization.ringHom_ext (.powers (X * (1 - X) : D[X]))
  exact Polynomial.ringHom_ext h ht

end Opens

section Coordinates

variable (R : Type*) [CommRing R]

def constB : R →+* Coeff R := (baseConst (Punctured R)).comp (punctConst R)

abbrev iX := algebraMap (Coeff R) (XRing R)
abbrev iY := algebraMap (Coeff R) (YRing R)

def constX : R →+* XRing R := (iX R).comp (constB R)
def constY : R →+* YRing R := (iY R).comp (constB R)

def sX : XRing R := iX R (sCoord (Punctured R))
def uX : XRing R := iX R (uCoord R)
def zX : XRing R := AdjoinRoot.root _
def uY : YRing R := iY R (uCoord R)
def tY : YRing R := t (sCoord (Punctured R))

/-- The ring map of the finite normalization. -/
def ν : XRing R →+* YRing R := (pullback (sCoord (Punctured R)) (uCoord R - 3)).toRingHom

@[simp] theorem ν_scalar (b : Coeff R) : ν R (iX R b) = iY R b :=
  (pullback (sCoord (Punctured R)) (uCoord R - 3)).commutes b

@[simp] theorem ν_const (r : R) : ν R (constX R r) = constY R r := ν_scalar R _
@[simp] theorem ν_s : ν R (sX R) = tY R * (1 - tY R) :=
  (ν_scalar R _).trans (t_relation _).symm
@[simp] theorem ν_u : ν R (uX R) = uY R := ν_scalar R _
@[simp] theorem ν_z : ν R (zX R) = (uY R - 3) * (2 * tY R - 1) := by
  have h := pullback_z (sCoord (Punctured R)) (uCoord R - 3)
  rw [map_sub, map_ofNat] at h
  exact h

theorem equation : zX R ^ 2 = (uX R - 3) ^ 2 * (1 - 4 * sX R) := by
  have h := AdjoinRoot.eval₂_root
    (X ^ 2 - C ((uCoord R - 3) ^ 2 * (1 - 4 * sCoord (Punctured R))))
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C] at h
  have he : zX R ^ 2 = iX R ((uCoord R - 3) ^ 2 * (1 - 4 * sCoord (Punctured R))) :=
    sub_eq_zero.mp h
  simp only [map_mul, map_pow, map_sub, map_ofNat, map_one] at he
  exact he

theorem sX_unit : IsUnit (sX R) := (s_unit (Punctured R)).map (iX R)

theorem uX_unit : IsUnit (uX R * (1 - uX R)) := by
  have h := ((t_unit R).map (baseConst (Punctured R))).map (iX R)
  simp only [map_mul, map_sub, map_one] at h
  exact h

variable {R} {A : Type*} [CommRing A]

theorem coeff_ext {f g : Coeff R →+* A}
    (h : ∀ r, f (constB R r) = g (constB R r))
    (hu : f (uCoord R) = g (uCoord R))
    (hs : f (sCoord (Punctured R)) = g (sCoord (Punctured R))) : f = g := by
  refine base_ext ?_ hs
  have he : f.comp (baseConst (Punctured R)) = g.comp (baseConst (Punctured R)) :=
    punct_ext h hu
  exact DFunLike.congr_fun he

theorem x_ext {f g : XRing R →+* A}
    (h : ∀ r, f (constX R r) = g (constX R r))
    (hs : f (sX R) = g (sX R)) (hu : f (uX R) = g (uX R))
    (hz : f (zX R) = g (zX R)) : f = g := by
  apply AdjoinRoot.ringHom_ext _ hz
  exact coeff_ext h hu hs

theorem cover_ext {B : Type*} [CommRing B] {s : B} {f g : Cover s →+* A}
    (h : ∀ b, f (algebraMap B (Cover s) b) = g (algebraMap B (Cover s) b))
    (ht : f (t s) = g (t s)) : f = g := by
  apply RingHom.ext
  intro x
  have hx : x = algebraMap B (Cover s) x.re + algebraMap B (Cover s) x.im * t s := by
    ext <;> simp [t]
  rw [hx, map_add, map_add, map_mul, map_mul, h, h, ht]

theorem y_ext {f g : YRing R →+* A} (h : ∀ r, f (constY R r) = g (constY R r))
    (hu : f (uY R) = g (uY R)) (ht : f (tY R) = g (tY R)) : f = g := by
  have he : f.comp (iY R) = g.comp (iY R) := by
    refine coeff_ext h hu ?_
    change f (iY R (sCoord _)) = g (iY R (sCoord _))
    rw [show iY R (sCoord _) = tY R * (1 - tY R) from (t_relation _).symm]
    simp only [map_mul, map_sub, map_one, ht]
  exact cover_ext (DFunLike.congr_fun he) ht

end Coordinates

section Evaluation

variable {B A : Type*} [CommRing B] [CommRing A]

/-- A point of the hypersurface from a map of the coefficient ring and a value of `z`. -/
def xLift (s d : B) (f : B →+* A) (z : A) (hz : z ^ 2 = f d ^ 2 * (1 - 4 * f s)) :
    Hypersurface s d →+* A :=
  AdjoinRoot.lift f z (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]
    simp only [map_mul, map_pow, map_sub, map_one, map_ofNat, hz, sub_self])

@[simp] theorem xLift_scalar (s d : B) (f : B →+* A) (z : A)
    (hz : z ^ 2 = f d ^ 2 * (1 - 4 * f s)) (b : B) :
    xLift s d f z hz (algebraMap B (Hypersurface s d) b) = f b := by
  unfold xLift
  exact AdjoinRoot.lift_of _

@[simp] theorem xLift_z (s d : B) (f : B →+* A) (z : A)
    (hz : z ^ 2 = f d ^ 2 * (1 - 4 * f s)) :
    xLift s d f z hz (AdjoinRoot.root _) = z := AdjoinRoot.lift_root _

/-- Evaluation in the quadratic cover, valid even when the target is nonreduced. -/
def yLift (s : B) (f : B →+* A) (a : A) (ha : a * (1 - a) = f s) : Cover s →+* A := by
  letI := f.toAlgebra
  have he : a * a = (-s) • (1 : A) + (1 : B) • a := by
    change a * a = f (-s) * 1 + f 1 * a
    rw [map_neg, map_one, ← ha]
    ring
  exact (QuadraticAlgebra.lift ⟨a, he⟩ : Cover s →ₐ[B] A).toRingHom

theorem yLift_apply (s : B) (f : B →+* A) (a : A) (ha : a * (1 - a) = f s) (x : Cover s) :
    yLift s f a ha x = f x.re + f x.im * a := by
  change f x.re * 1 + f x.im * a = _
  rw [mul_one]

@[simp] theorem yLift_scalar (s : B) (f : B →+* A) (a : A) (ha : a * (1 - a) = f s) (b : B) :
    yLift s f a ha (algebraMap B (Cover s) b) = f b := by
  rw [yLift_apply]
  simp

@[simp] theorem yLift_t (s : B) (f : B →+* A) (a : A) (ha : a * (1 - a) = f s) :
    yLift s f a ha (t s) = a := by
  rw [yLift_apply]
  simp [t]

/-- Kernel calculation by substituting coordinates in the quotient itself. -/
private theorem kernel_eq (f : B →+* A) (I : Ideal B) (h : I ≤ RingHom.ker f)
    (g : A →+* B ⧸ I) (hg : g.comp f = Ideal.Quotient.mk I) : RingHom.ker f = I := by
  refine le_antisymm ?_ h
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← hg, RingHom.comp_apply, hx, map_zero]

end Evaluation

section Curve

variable (R : Type*) [CommRing R]

/-- The conductor centre in the coordinates of the open hypersurface. -/
def center : Ideal (XRing R) := Ideal.span {uX R - 3, zX R}

/-- The equation of its scheme-theoretic inverse image on the cover. -/
def upstairs : Ideal (YRing R) := Ideal.span {uY R - 3}

theorem center_map : Ideal.map (ν R) (center R) = upstairs R := by
  simp only [center, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_sub,
    ν_u, map_ofNat, ν_z]
  apply le_antisymm
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    have h : uY R - 3 ∈ upstairs R := Ideal.subset_span (Set.mem_singleton _)
    exact ⟨h, Ideal.mul_mem_right _ _ h⟩
  · exact Ideal.span_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))

theorem at_three {A : Type*} [CommRing A] (f : R →+* A) (h6 : IsUnit (6 : R)) :
    IsUnit ((3 : A) * (1 - 3)) := by
  rw [show (3 : A) * (1 - 3) = -6 by ring]
  simpa only [map_ofNat] using (h6.map f).neg

variable (h6 : IsUnit (6 : R))

def restrictB : Coeff R →+* Base R :=
  atBase (atPunct (baseConst R) 3 (at_three R (baseConst R) h6)) (sCoord R) (s_unit R)

@[simp] theorem restrictB_u : restrictB R h6 (uCoord R) = 3 := by
  change restrictB R h6 (baseConst _ (tCoord R)) = _
  rw [restrictB, atBase_const, atPunct_t]

/-- The closed Laurent line `u=3, z=0`, including its nonzero `s` coordinate. -/
def restrictX : XRing R →+* Base R :=
  xLift _ _ (restrictB R h6) 0 (by simp [map_ofNat])

@[simp] theorem restrictX_const (r : R) : restrictX R h6 (constX R r) = baseConst R r := by
  rw [restrictX, constX, RingHom.comp_apply, iX, xLift_scalar, constB, RingHom.comp_apply,
    restrictB, atBase_const, atPunct_const]

@[simp] theorem restrictX_s : restrictX R h6 (sX R) = sCoord R := by
  rw [restrictX, sX, iX, xLift_scalar, restrictB, atBase_s]

@[simp] theorem restrictX_u : restrictX R h6 (uX R) = 3 := by
  rw [restrictX, uX, iX, xLift_scalar, restrictB_u]

@[simp] theorem restrictX_z : restrictX R h6 (zX R) = 0 := by
  rw [restrictX, zX, xLift_z]

theorem restrictX_surjective : Function.Surjective (restrictX R h6) := by
  let g := atBase (constX R) (sX R) (sX_unit R)
  have he : (restrictX R h6).comp g = RingHom.id _ := by
    apply base_ext <;> simp [g]
  exact Function.RightInverse.surjective (f := restrictX R h6) (g := g) (DFunLike.congr_fun he)

theorem kernelX : RingHom.ker (restrictX R h6) = center R := by
  let q := Ideal.Quotient.mk (center R)
  have hu : q (uX R) = 3 := by
    have hz : q (uX R - 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_insert _ _))
    rw [map_sub, map_ofNat] at hz
    exact sub_eq_zero.mp hz
  have hz : q (zX R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  apply kernel_eq _ _ _ (atBase (q.comp (constX R)) (q (sX R)) ((sX_unit R).map q))
  · change _ = q
    apply x_ext <;> simp [hu, hz, map_ofNat]
  · simp [center, Ideal.span_le, Set.insert_subset_iff, RingHom.mem_ker, map_ofNat]

/-- The reduced centre is literally `Spec R[s,1/s]`. -/
def curveEquiv : (XRing R ⧸ center R) ≃+* Base R :=
  (Ideal.quotEquivOfEq (kernelX R h6).symm).trans
    (RingHom.quotientKerEquivOfSurjective (restrictX_surjective R h6))

include h6 in
theorem center_prime [IsDomain R] : (center R).IsPrime := by
  have : IsDomain (Base R) := Localization.Away.isDomain X_ne_zero
  rw [← kernelX R h6]
  exact RingHom.ker_isPrime _

end Curve

section Upstairs

variable (R : Type*) [CommRing R] (h6 : IsUnit (6 : R))

/-- The morphism on the two curves, parametrized by `s=t(1-t)`. -/
def alongCurve : Base R →+* Punctured R :=
  atBase (punctConst R) (tCoord R * (1 - tCoord R)) (t_unit R)

@[simp] theorem alongCurve_s : alongCurve R (sCoord R) = tCoord R * (1 - tCoord R) :=
  atBase_s _ _ _

def restrictY : YRing R →+* Punctured R :=
  yLift _ ((alongCurve R).comp (restrictB R h6)) (tCoord R) (by
    rw [RingHom.comp_apply, restrictB, atBase_s, alongCurve_s])

@[simp] theorem restrictY_const (r : R) : restrictY R h6 (constY R r) = punctConst R r := by
  rw [restrictY, constY, RingHom.comp_apply, iY, yLift_scalar, RingHom.comp_apply, constB,
    RingHom.comp_apply, restrictB, atBase_const, atPunct_const, alongCurve, atBase_const]

@[simp] theorem restrictY_u : restrictY R h6 (uY R) = 3 := by
  rw [restrictY, uY, iY, yLift_scalar, RingHom.comp_apply, restrictB_u, map_ofNat]

@[simp] theorem restrictY_t : restrictY R h6 (tY R) = tCoord R := by
  rw [restrictY, tY, yLift_t]

/-- Commutativity on coordinate rings, so the left and right quotients describe
precisely the restriction of the given normalization map. -/
theorem on_curves : (restrictY R h6).comp (ν R) = (alongCurve R).comp (restrictX R h6) := by
  apply x_ext <;> simp [map_ofNat, alongCurve]

theorem tY_unit : IsUnit (tY R * (1 - tY R)) := by
  rw [← ν_s]
  exact (sX_unit R).map (ν R)

theorem restrictY_surjective : Function.Surjective (restrictY R h6) := by
  let g := atPunct (constY R) (tY R) (tY_unit R)
  have he : (restrictY R h6).comp g = RingHom.id _ := by
    apply punct_ext <;> simp [g]
  exact Function.RightInverse.surjective (f := restrictY R h6) (g := g) (DFunLike.congr_fun he)

theorem kernelY : RingHom.ker (restrictY R h6) = upstairs R := by
  let q := Ideal.Quotient.mk (upstairs R)
  have hu : q (uY R) = 3 := by
    have hz : q (uY R - 3) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.subset_span (Set.mem_singleton _))
    rw [map_sub, map_ofNat] at hz
    exact sub_eq_zero.mp hz
  have ht : IsUnit (q (tY R) * (1 - q (tY R))) := by
    simpa only [map_mul, map_sub, map_one] using (tY_unit R).map q
  apply kernel_eq _ _ _ (atPunct (q.comp (constY R)) (q (tY R)) ht)
  · change _ = q
    apply y_ext <;> simp [hu, map_ofNat]
  · rw [upstairs, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_sub,
      restrictY_u, map_ofNat, sub_self]

/-- Scheme-theoretic inverse image, with no reduction needed. -/
def upstairsEquiv : (YRing R ⧸ Ideal.map (ν R) (center R)) ≃+* Punctured R :=
  (Ideal.quotEquivOfEq ((center_map R).trans (kernelY R h6).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (restrictY_surjective R h6))

include h6 in
theorem upstairs_prime [IsDomain R] : (Ideal.map (ν R) (center R)).IsPrime := by
  have hn : (X * (1 - X) : R[X]) ≠ 0 := by
    apply mul_ne_zero X_ne_zero
    intro h
    have he := congrArg (eval (0 : R)) h
    simp at he
  have : IsDomain (Punctured R) := Localization.Away.isDomain hn
  rw [center_map, ← kernelY R h6]
  exact RingHom.ker_isPrime _

end Upstairs

section Jacobian

inductive Axis where
  | s | u | z
  deriving DecidableEq

variable (R : Type*) [CommRing R]

/-- Polynomial before localizing and taking the quotient. -/
def polynomial : MvPolynomial Axis R :=
  MvPolynomial.X .z ^ 2 - (MvPolynomial.X .u - MvPolynomial.C 3) ^ 2 *
    (1 - MvPolynomial.C 4 * MvPolynomial.X .s)

def coord : Axis → XRing R
  | .s => sX R
  | .u => uX R
  | .z => zX R

/-- Restrict the actual formal derivatives to the localized hypersurface. -/
def partialAt (i : Axis) : XRing R :=
  MvPolynomial.eval₂Hom (constX R) (coord R) (MvPolynomial.pderiv i (polynomial R))

theorem polynomial_zero : MvPolynomial.eval₂Hom (constX R) (coord R) (polynomial R) = 0 := by
  simp only [polynomial, map_sub, map_mul, map_pow, map_one,
    MvPolynomial.eval₂Hom_X', coord, map_ofNat, equation, sub_self]

theorem partial_values (i : Axis) : partialAt R i = match i with
    | .s => 4 * (uX R - 3) ^ 2
    | .u => -2 * ((uX R - 3) * (1 - 4 * sX R))
    | .z => 2 * zX R := by
  simp only [partialAt, polynomial, map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_one, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X]
  cases i <;>
    simp only [Pi.single_apply, ↓reduceIte, reduceCtorEq, map_mul, map_pow, map_sub, map_add,
      map_one, map_zero, map_ofNat, map_natCast, MvPolynomial.eval₂Hom_X', coord] <;> ring

def jacobian : Ideal (XRing R) := Ideal.span (Set.range (partialAt R))

theorem jacobian_le_iff (h6 : IsUnit (6 : R)) (I : Ideal (XRing R)) :
    jacobian R ≤ I ↔ (uX R - 3) ^ 2 ∈ I ∧
      (uX R - 3) * (1 - 4 * sX R) ∈ I ∧ zX R ∈ I := by
  have h2 : IsUnit (2 : XRing R) := by
    simpa only [map_ofNat] using (Surface.two_unit R h6).map (iX R)
  have h4 : IsUnit (4 : XRing R) := by
    rw [show (4 : XRing R) = 2 ^ 2 by ring]
    exact h2.pow 2
  rw [jacobian, Ideal.span_le, Set.range_subset_iff]
  simp only [SetLike.mem_coe, partial_values]
  constructor
  · intro h
    exact ⟨(I.unit_mul_mem_iff_mem h4).mp (h .s),
      (I.unit_mul_mem_iff_mem h2.neg).mp (h .u), (I.unit_mul_mem_iff_mem h2).mp (h .z)⟩
  · rintro ⟨hs, hu, hz⟩ (_ | _ | _)
    · exact I.mul_mem_left _ hs
    · exact I.mul_mem_left _ hu
    · exact I.mul_mem_left _ hz

/-- The extra factors account for the nonreduced Jacobian structure at `4s=1`. -/
theorem jacobian_eq (h6 : IsUnit (6 : R)) : jacobian R =
    Ideal.span {(uX R - 3) ^ 2, (uX R - 3) * (1 - 4 * sX R), zX R} := by
  apply le_antisymm
  · rw [jacobian_le_iff R h6]
    exact ⟨Ideal.subset_span (by simp), Ideal.subset_span (by simp), Ideal.subset_span (by simp)⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact (jacobian_le_iff R h6 _).mp le_rfl

/-- Over a domain with 6 invertible the radical is the ideal of the closed Laurent line. -/
theorem radical_jacobian [IsDomain R] (h6 : IsUnit (6 : R)) :
    (jacobian R).radical = center R := by
  apply le_antisymm
  · rw [(center_prime R h6).radical_le_iff, jacobian_le_iff R h6]
    have hd : uX R - 3 ∈ center R := Ideal.subset_span (Set.mem_insert _ _)
    exact ⟨by rw [sq (uX R - 3)]; exact (center R).mul_mem_left _ hd,
      (center R).mul_mem_right _ hd, Ideal.subset_span (by simp)⟩
  · obtain ⟨hd, _, hz⟩ := (jacobian_le_iff R h6 _).mp le_rfl
    rw [center, Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Ideal.mem_radical_iff.mpr ⟨2, hd⟩, Ideal.le_radical hz⟩

/-- Identification with the conductor, tested on every element of the original quotient. -/
theorem jacobian_conductor [IsDomain R] (h6 : IsUnit (6 : R)) (x : XRing R) :
    x ∈ (jacobian R).radical ↔ ∀ y, ν R x * y ∈ ImageRing R := by
  have : IsDomain (Punctured R) := by
    apply Localization.Away.isDomain
    apply mul_ne_zero X_ne_zero
    intro h
    have he := congrArg (eval (0 : R)) h
    simp at he
  have : IsDomain (Coeff R) := Localization.Away.isDomain X_ne_zero
  rw [radical_jacobian R h6, center]
  have h := conductor_ideal _ _ (two_d_ne R h6) (Surface.two_unit R h6) x
  rw [map_sub, map_ofNat] at h
  exact h.symm

end Jacobian

section Fibres

variable {R A K : Type*} [CommRing R] [CommRing A] [Field K]

/-- Points of the normalization over `x`. Fixing the restriction to `X` fixes the
coefficient map as well. No choice of coordinates on the target field is required. -/
def fibre (x : XRing R →+* A) : Set (YRing R →+* A) := {y | y.comp (ν R) = x}

/-- The two open conditions in §7 are forced by the localized coordinate rings. -/
theorem openX (x : XRing R →+* K) :
    x (sX R) ≠ 0 ∧ x (uX R) ≠ 0 ∧ x (uX R) ≠ 1 := by
  have hu := ((uX_unit R).map x).ne_zero
  rw [map_mul, map_sub, map_one, mul_ne_zero_iff] at hu
  exact ⟨((sX_unit R).map x).ne_zero, hu.1, (sub_ne_zero.mp hu.2).symm⟩

theorem openY (y : YRing R →+* K) :
    y (tY R) ≠ 0 ∧ y (tY R) ≠ 1 ∧ y (uY R) ≠ 0 ∧ y (uY R) ≠ 1 := by
  have ht := ((tY_unit R).map y).ne_zero
  rw [map_mul, map_sub, map_one, mul_ne_zero_iff] at ht
  refine ⟨ht.1, (sub_ne_zero.mp ht.2).symm, ?_⟩
  simpa only [RingHom.comp_apply, ν_u] using (openX (y.comp (ν R))).2

theorem point_eq (x : XRing R →+* A) :
    x (zX R) ^ 2 = (x (uX R) - 3) ^ 2 * (1 - 4 * x (sX R)) := by
  simpa only [map_pow, map_mul, map_sub, map_one, map_ofNat] using congrArg x (equation R)

theorem point_over_three (x : XRing R →+* K) (hu : x (uX R) = 3) : x (zX R) = 0 := by
  have hz := point_eq x
  simpa [hu] using hz

theorem fibre_coordinates {x : XRing R →+* A} {y : YRing R →+* A} (hy : y ∈ fibre x) :
    y (tY R) * (1 - y (tY R)) = x (sX R) ∧
    (x (uX R) - 3) * (2 * y (tY R) - 1) = x (zX R) := by
  change y.comp (ν R) = x at hy
  rw [← hy]
  simp only [RingHom.comp_apply, ν_s, ν_u, ν_z, map_mul, map_sub, map_one, map_ofNat, and_self]

def yAt (x : XRing R →+* A) (a : A) (ha : a * (1 - a) = x (sX R)) : YRing R →+* A :=
  yLift _ (x.comp (iX R)) a ha

@[simp] theorem yAt_t (x : XRing R →+* A) (a : A) (ha : a * (1 - a) = x (sX R)) :
    yAt x a ha (tY R) = a := yLift_t _ _ _ _

theorem yAt_mem (x : XRing R →+* A) (a : A) (ha : a * (1 - a) = x (sX R))
    (hz : (x (uX R) - 3) * (2 * a - 1) = x (zX R)) : yAt x a ha ∈ fibre x := by
  change (yAt x a ha).comp (ν R) = x
  have hb (b : Coeff R) : yAt x a ha (iY R b) = x (iX R b) := yLift_scalar _ _ _ _ _
  apply AdjoinRoot.ringHom_ext
  · exact RingHom.ext fun b ↦ (congrArg (yAt x a ha) (ν_scalar R b)).trans (hb b)
  · change yAt x a ha (ν R (zX R)) = x (zX R)
    simp only [ν_z, map_mul, map_sub, uY, hb, map_ofNat, yAt_t, map_one]
    exact hz

theorem fibre_ext {x : XRing R →+* A} {y y' : YRing R →+* A}
    (hy : y ∈ fibre x) (hy' : y' ∈ fibre x) (ht : y (tY R) = y' (tY R)) : y = y' := by
  have he : y.comp (ν R) = y'.comp (ν R) := Eq.trans hy (Eq.symm hy')
  refine cover_ext (fun b ↦ ?_) ht
  simpa only [RingHom.comp_apply, ν_scalar] using DFunLike.congr_fun he (iX R b)

/-- Exact double-point identification, including the coefficient map. -/
theorem crossing_iff (h6 : IsUnit (6 : R)) (y y' : YRing R →+* K) :
    y.comp (ν R) = y'.comp (ν R) ↔ y = y' ∨
      (∀ r, y (constY R r) = y' (constY R r)) ∧ y (uY R) = 3 ∧ y' (uY R) = 3 ∧
        y' (tY R) = 1 - y (tY R) := by
  constructor
  · intro he
    have hc (r : R) : y (constY R r) = y' (constY R r) := by
      simpa only [RingHom.comp_apply, ν_const] using DFunLike.congr_fun he (constX R r)
    have hu : y (uY R) = y' (uY R) := by
      simpa only [RingHom.comp_apply, ν_u] using DFunLike.congr_fun he (uX R)
    have hs := DFunLike.congr_fun he (sX R)
    have hz := DFunLike.congr_fun he (zX R)
    simp only [RingHom.comp_apply, ν_s, ν_z, map_mul, map_sub, map_ofNat, map_one, ← hu] at hs hz
    by_cases ht : y (tY R) = y' (tY R)
    · exact .inl (y_ext hc hu ht)
    have h2 : (2 : K) ≠ 0 := by
      simpa only [map_ofNat] using (((Surface.two_unit R h6).map (iY R)).map y).ne_zero
    have hu3 : y (uY R) = 3 := by
      by_contra h
      exact ht (mul_left_cancel₀ h2 (sub_left_inj.mp (mul_left_cancel₀ (sub_ne_zero.mpr h) hz)))
    exact .inr ⟨hc, hu3, hu.symm.trans hu3, (surfaceFibrePair rfl hs.symm).resolve_left (Ne.symm ht)⟩
  · rintro (rfl | ⟨hc, hu, hu', ht⟩)
    · rfl
    apply x_ext
    · intro r
      simp only [RingHom.comp_apply, ν_const, hc]
    · simp only [RingHom.comp_apply, ν_s, map_mul, map_sub, map_one, ht]
      ring
    · simp only [RingHom.comp_apply, ν_u, hu, hu']
    · simp only [RingHom.comp_apply, ν_z, map_mul, map_sub, map_ofNat, hu, hu', sub_self, zero_mul]

/-- Both curve points `t` and `1-t` occur as morphisms out of the localized ring,
and there are no other morphisms in the fibre. -/
theorem curve_pair (x : XRing R →+* K) (hu : x (uX R) = 3)
    (a : K) (ha : a * (1 - a) = x (sX R)) :
    ∃ y y' : YRing R →+* K, fibre x = {y, y'} ∧ y (tY R) = a ∧
      y' (tY R) = 1 - a ∧ (y = y' ↔ a = 1 - a) := by
  have hz := point_over_three x hu
  have hb : (1 - a) * (1 - (1 - a)) = x (sX R) := by rw [← ha]; ring
  let y := yAt x a ha
  let y' := yAt x (1 - a) hb
  have hy : y ∈ fibre x := yAt_mem _ _ _ (by rw [hu, sub_self, zero_mul, hz])
  have hy' : y' ∈ fibre x := yAt_mem _ _ _ (by rw [hu, sub_self, zero_mul, hz])
  have ht : y (tY R) = a := yAt_t _ _ _
  have ht' : y' (tY R) = 1 - a := yAt_t _ _ _
  refine ⟨y, y', ?_, ht, ht', ?_⟩
  · ext v
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hv
      rcases surfaceFibrePair ha (fibre_coordinates hv).1 with h | h
      · exact .inl (fibre_ext hv hy (h.trans ht.symm))
      · exact .inr (fibre_ext hv hy' (h.trans ht'.symm))
    · rintro (rfl | rfl) <;> assumption
  · rw [← ht', ← ht]
    exact ⟨fun h ↦ DFunLike.congr_fun h _, fibre_ext hy hy'⟩

theorem off_curve (h6 : IsUnit (6 : R)) (x : XRing R →+* K) (hu : x (uX R) ≠ 3) :
    ∃ y, fibre x = {y} := by
  have h2 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using (((Surface.two_unit R h6).map (iX R)).map x).ne_zero
  obtain ⟨a, ⟨ha, hz⟩, huniq⟩ := surfaceInverse h2 hu (point_eq x)
  have hy := yAt_mem x a ha hz
  refine ⟨yAt x a ha, Set.ext fun v ↦ ?_⟩
  rw [Set.mem_singleton_iff]
  exact ⟨fun hv ↦ fibre_ext hv hy ((huniq _ (fibre_coordinates hv)).trans (yAt_t _ _ _).symm),
    fun e ↦ e.symm ▸ hy⟩

theorem branch_iff (a s : K) (ha : a * (1 - a) = s) : a = 1 - a ↔ 4 * s = 1 := by
  have he : (a - (1 - a)) ^ 2 = 1 - 4 * s := by rw [← ha]; ring
  rw [← sub_eq_zero, ← sq_eq_zero_iff, he, sub_eq_zero, eq_comm]

open scoped Classical in
/-- All geometric fibres, including the single branch value on the singular curve. -/
theorem geometric_fibre [IsAlgClosed K] (h6 : IsUnit (6 : R)) (x : XRing R →+* K) :
    (fibre x).ncard = if x (uX R) = 3 ∧ 4 * x (sX R) ≠ 1 then 2 else 1 := by
  by_cases hu : x (uX R) = 3
  · have h2 : (2 : K) ≠ 0 := by
      simpa only [map_ofNat] using (((Surface.two_unit R h6).map (iX R)).map x).ne_zero
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * x (sX R)) zero_lt_two
    have ha := (surfaceChartInverse h2 hw).1
    obtain ⟨y, y', he, _, _, hyy⟩ := curve_pair x hu _ ha
    rw [branch_iff _ _ ha] at hyy
    rw [he]
    by_cases hs : 4 * x (sX R) = 1
    · rw [hyy.mpr hs, Set.pair_eq_singleton, Set.ncard_singleton, ite_eq_right (fun h ↦ h.2 hs)]
    · rw [Set.ncard_pair (hyy.not.mpr hs), ite_eq_left ⟨hu, hs⟩]
  · obtain ⟨y, he⟩ := off_curve h6 x hu
    rw [he, Set.ncard_singleton, ite_eq_right (fun h ↦ hu h.1)]

end Fibres

section FibreAlgebra

variable {K : Type*} [Field K] (h6 : IsUnit (6 : K)) (s : Kˣ)

/-- The closed point `(s,3,0)` on the surface over `K`, for every invertible `s`. -/
def curvePoint : XRing K →+* K :=
  (atBase (RingHom.id K) (s : K) s.isUnit).comp (restrictX K h6)

@[simp] theorem curvePoint_const (a : K) : curvePoint h6 s (constX K a) = a := by
  simp [curvePoint]

@[simp] theorem curvePoint_s : curvePoint h6 s (sX K) = s := by simp [curvePoint]
@[simp] theorem curvePoint_u : curvePoint h6 s (uX K) = 3 := by simp [curvePoint, map_ofNat]
@[simp] theorem curvePoint_z : curvePoint h6 s (zX K) = 0 := by simp [curvePoint]

/-- Coordinate ring of the scheme-theoretic fibre over the indicated closed point. -/
abbrev FibreRing := YRing K ⧸ Ideal.map (ν K) (RingHom.ker (curvePoint h6 s))

private def overPoint : XRing K →+* Cover (s : K) :=
  (algebraMap K (Cover (s : K))).comp (curvePoint h6 s)

private def specialize : YRing K →+* Cover (s : K) :=
  yAt (overPoint h6 s) (t (s : K)) (by rw [overPoint, RingHom.comp_apply, curvePoint_s, t_relation])

private theorem specialize_comp : (specialize h6 s).comp (ν K) = overPoint h6 s := by
  apply yAt_mem
  simp only [overPoint, RingHom.comp_apply, curvePoint_u, curvePoint_z, map_ofNat, map_zero,
    sub_self, zero_mul]

private theorem specialize_const (a : K) :
    specialize h6 s (constY K a) = algebraMap K (Cover (s : K)) a := by
  rw [← ν_const, ← RingHom.comp_apply, specialize_comp, overPoint, RingHom.comp_apply,
    curvePoint_const]

private theorem specialize_t : specialize h6 s (tY K) = t (s : K) := yAt_t _ _ _

private theorem specialize_u : specialize h6 s (uY K) = 3 := by
  rw [← ν_u, ← RingHom.comp_apply, specialize_comp, overPoint, RingHom.comp_apply,
    curvePoint_u, map_ofNat]

private theorem specialize_surjective : Function.Surjective (specialize h6 s) := by
  intro x
  refine ⟨constY K x.re + constY K x.im * tY K, ?_⟩
  rw [map_add, map_mul, specialize_const, specialize_const, specialize_t]
  ext <;> simp [t]

private theorem specialize_le :
    Ideal.map (ν K) (RingHom.ker (curvePoint h6 s)) ≤ RingHom.ker (specialize h6 s) := by
  apply Ideal.map_le_iff_le_comap.mpr
  intro b hb
  have he : specialize h6 s (ν K b) = algebraMap K (Cover (s : K)) (curvePoint h6 s b) :=
    DFunLike.congr_fun (specialize_comp h6 s) b
  exact RingHom.mem_ker.mpr (he.trans ((congrArg (algebraMap K (Cover (s : K)))
    (RingHom.mem_ker.mp hb)).trans (map_zero _)))

private theorem specialize_kernel : RingHom.ker (specialize h6 s) =
    Ideal.map (ν K) (RingHom.ker (curvePoint h6 s)) := by
  let J := Ideal.map (ν K) (RingHom.ker (curvePoint h6 s))
  let q := Ideal.Quotient.mk J
  have he (b : XRing K) : q (ν K b) = q (constY K (curvePoint h6 s b)) := by
    have hb : b - constX K (curvePoint h6 s b) ∈ RingHom.ker (curvePoint h6 s) := by
      rw [RingHom.sub_mem_ker_iff, curvePoint_const]
    have h : q (ν K (b - constX K (curvePoint h6 s b))) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)
    rw [map_sub, ν_const, map_sub] at h
    exact sub_eq_zero.mp h
  have hu := he (uX K)
  rw [ν_u, curvePoint_u, map_ofNat, map_ofNat] at hu
  have ht := he (sX K)
  rw [ν_s, curvePoint_s, map_mul, map_sub, map_one] at ht
  refine kernel_eq (specialize h6 s) J (specialize_le h6 s)
    (yLift (s : K) (q.comp (constY K)) (q (tY K)) ht) ?_
  change _ = q
  apply y_ext
  · intro a
    rw [RingHom.comp_apply, specialize_const, yLift_scalar, RingHom.comp_apply]
  · rw [RingHom.comp_apply, specialize_u, map_ofNat, hu]
  · rw [RingHom.comp_apply, specialize_t, yLift_t]

/-- The fibre has the full quadratic algebra, even when the two points coincide. -/
def fibreEquiv : FibreRing h6 s ≃+* Cover (s : K) :=
  (Ideal.quotEquivOfEq (specialize_kernel h6 s).symm).trans
    (RingHom.quotientKerEquivOfSurjective (specialize_surjective h6 s))

/-- At the branch value the fibre is the algebra of dual numbers. -/
def branchEquiv (hs : 4 * (s : K) = 1) : FibreRing h6 s ≃+* QuadraticAlgebra K 0 0 := by
  have h2 : (2 : K) ≠ 0 :=
    (show IsUnit (2 : K) from isUnit_of_dvd_unit ⟨3, by ring⟩ h6).ne_zero
  refine (fibreEquiv h6 s).trans (QuadraticAlgebra.changeGeneratorEquiv 0 0 1 (1 / 2 : K)
    ?_ ?_).toRingEquiv
  · simp only [Units.val_one, one_pow, mul_zero, zero_mul, sub_zero, zero_sub, neg_inj]
    field_simp
    linear_combination hs
  · simp only [Units.val_one, mul_zero, zero_add, mul_div_cancel₀ _ h2]

theorem branch_nilpotent (hs : 4 * (s : K) = 1) :
    ∃ ε : FibreRing h6 s, ε ≠ 0 ∧ ε ^ 2 = 0 := by
  let e := branchEquiv h6 s hs
  let ε : QuadraticAlgebra K 0 0 := ⟨0, 1⟩
  refine ⟨e.symm ε, ?_, ?_⟩
  · intro h
    have he : ε = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
    exact one_ne_zero (congrArg QuadraticAlgebra.im he : (1 : K) = 0)
  · rw [← map_pow, show ε ^ 2 = 0 by rw [sq]; ext <;> simp [ε], map_zero]

/-- Evaluation at the two different roots. Linear interpolation provides the inverse. -/
def splitEquiv (a : K) (ha : a * (1 - a) = (s : K)) (hs : 4 * (s : K) ≠ 1) :
    FibreRing h6 s ≃+* (K × K) := by
  have hn : a - (1 - a) ≠ 0 := sub_ne_zero.mpr ((branch_iff a _ ha).not.mpr hs)
  have hb : (1 - a) * (1 - (1 - a)) = (s : K) := by rw [← ha]; ring
  let f := yLift (s : K) (RingHom.id K) a ha
  let g := yLift (s : K) (RingHom.id K) (1 - a) hb
  refine (fibreEquiv h6 s).trans (RingEquiv.ofBijective (f.prod g) ⟨?_, ?_⟩)
  · intro x y h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [RingHom.prod_apply, f, g, yLift_apply, RingHom.id_apply] at h₁ h₂
    have hi : x.im = y.im := by
      apply mul_right_cancel₀ hn
      linear_combination h₁ - h₂
    rw [hi] at h₁
    exact QuadraticAlgebra.ext (add_right_cancel h₁) hi
  · rintro ⟨c, d⟩
    let m := (c - d) / (a - (1 - a))
    have hm : m * (a - (1 - a)) = c - d := div_mul_cancel₀ _ hn
    refine ⟨⟨c - m * a, m⟩, Prod.ext ?_ ?_⟩ <;>
      simp only [RingHom.prod_apply, f, g, yLift_apply, RingHom.id_apply]
    · ring
    · linear_combination -hm

theorem geometric_split [IsAlgClosed K] (hs : 4 * (s : K) ≠ 1) :
    Nonempty (FibreRing h6 s ≃+* (K × K)) := by
  have h2 : (2 : K) ≠ 0 :=
    (show IsUnit (2 : K) from isUnit_of_dvd_unit ⟨3, by ring⟩ h6).ne_zero
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * (s : K)) zero_lt_two
  exact ⟨splitEquiv h6 s _ (surfaceChartInverse h2 hw).1 hs⟩

set_option maxHeartbeats 650000 in
include h6 in
/-- A dual-number point at `4s=1` detects the nonzero class of `u-3` in the
Jacobian quotient. Its square and its product with `1-4s` vanish there. -/
theorem jacobian_nilpotent (hs : 4 * (s : K) = 1) :
    let q := Ideal.Quotient.mk (jacobian K)
    let δ := q (uX K - 3)
    δ ≠ 0 ∧ δ ^ 2 = 0 ∧ δ * q (1 - 4 * sX K) = 0 := by
  let A := QuadraticAlgebra K 0 0
  let ε : QuadraticAlgebra K 0 0 := ⟨0, 1⟩
  let r := algebraMap K A
  have hε : ε ^ 2 = 0 := by rw [sq]; ext <;> simp [ε]
  have hu : IsUnit ((3 + ε) * (1 - (3 + ε))) := by
    have ht : IsNilpotent (-5 * ε) := ⟨2, by rw [mul_pow, hε, mul_zero]⟩
    have hr : IsUnit (6 : A) := by simpa only [map_ofNat] using h6.map r
    rw [show (3 + ε) * (1 - (3 + ε)) = -6 + -5 * ε by linear_combination -hε]
    exact ht.isUnit_add_left_of_commute hr.neg (Commute.all _ _)
  let f := atBase (atPunct r (3 + ε) hu) (r (s : K)) (s.isUnit.map r)
  have hf : f (uCoord K - 3) = ε := by
    change f (baseConst _ (tCoord K) - 3) = ε
    unfold f
    rw [map_sub, map_ofNat, atBase_const, atPunct_t, add_sub_cancel_left]
  let x := xLift (sCoord (Punctured K)) (uCoord K - 3) f 0 (by rw [hf, hε]; simp)
  have hx : x (uX K - 3) = ε := by
    rw [map_sub, map_ofNat, ← hf, map_sub, map_ofNat, uX]
    unfold x iX
    rw [xLift_scalar]
  have hxz : x (zX K) = 0 := xLift_z _ _ _ _ _
  have hxs : x (1 - 4 * sX K) = 0 := by
    have he : x (sX K) = r (s : K) := by
      unfold x sX iX f
      rw [xLift_scalar, atBase_s]
    rw [map_sub, map_one, map_mul, map_ofNat, he]
    have hr := congrArg r hs
    rw [map_mul, map_ofNat, map_one] at hr
    rw [hr, sub_self]
  have H : jacobian K ≤ RingHom.ker x := by
    rw [jacobian_le_iff K h6]
    simp only [RingHom.mem_ker, map_pow, hx, hε, map_mul, hxs, mul_zero, hxz, and_self]
  obtain ⟨hd, hw, _⟩ := (jacobian_le_iff K h6 _).mp le_rfl
  dsimp only
  refine ⟨fun h ↦ ?_, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hd,
    by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hw⟩
  have he : ε = 0 := hx.symm.trans (RingHom.mem_ker.mp (H (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  exact one_ne_zero (congrArg QuadraticAlgebra.im he : (1 : K) = 0)

end FibreAlgebra

end Q478.Branch.Surface.Crossing
