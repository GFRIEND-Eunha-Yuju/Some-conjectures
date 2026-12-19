import Q478.SurfaceDimension
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Birational.Birational
import Mathlib.AlgebraicGeometry.FunctionField

/-!
# The resolution in Theorem 7.1

We use the actual quotient and quadratic cover of `SurfaceNormalization`. The open
on which the normalization is inverted is the complement of the Jacobian locus.
The inverse image of the reduced centre is taken scheme-theoretically.
-/

noncomputable section

namespace Q478.Branch.Surface.Resolution

open Crossing CategoryTheory AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

abbrev ground := Spec (CommRingCat.of R)
abbrev XSpec := Spec (CommRingCat.of (XRing R))
abbrev YSpec := Spec (CommRingCat.of (YRing R))

def pX : XSpec R ⟶ ground R := Spec.map (CommRingCat.ofHom (constX R))
def pY : YSpec R ⟶ ground R := Spec.map (CommRingCat.ofHom (constY R))

/-- The map `s = t(1-t), z = (u-3)(2t-1)` from §7. -/
def π : YSpec R ⟶ XSpec R := Spec.map (CommRingCat.ofHom (ν R))

@[reassoc] theorem π_over : π R ≫ pX R = pY R := by
  rw [π, pX, pY, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (ν R).comp (constX R) = constY R from RingHom.ext (ν_const R)]

theorem ν_finite : (ν R).Finite := by
  apply RingHom.Finite.of_comp_finite (f := iX R)
  rw [show (ν R).comp (iX R) = iY R from RingHom.ext (ν_scalar R)]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance π_finite : IsFinite (π R) :=
  (IsFinite.SpecMap_iff (CommRingCat.ofHom (ν R))).mpr (ν_finite R)

theorem π_proper : IsProper (π R) := inferInstance

theorem π_surjective [IsDomain R] (h6 : IsUnit (6 : R)) : Surjective (π R) := by
  have hi : Function.Injective (ν R) := fun _ _ h =>
    (surfaceEquiv R h6).injective (Subtype.ext h)
  exact ⟨(ν_finite R).to_isIntegral.comap_surjective hi⟩

private theorem finite_fibre {T S : Scheme.{u}} (f : T ⟶ S) [IsFinite f] (x : S) :
    (f ⁻¹' {x}).Finite := Scheme.Hom.finite_preimage_singleton _ _

/-- This includes fibres after arbitrary extensions of the residue field. -/
theorem finite_after_base_change {T : Scheme.{u}} (g : T ⟶ XSpec R) (x : T) :
    (Limits.pullback.snd (π R) g ⁻¹' {x}).Finite :=
  finite_fibre _ _

section Smooth

open Polynomial

private theorem line_smooth : (C : R →+* R[X]).IsStandardSmoothOfRelativeDimension 1 := by
  let e := MvPolynomial.uniqueAlgEquiv R (Fin 1)
  have h : (algebraMap R (MvPolynomial (Fin 1) R)).IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance
  rw [show (C : R →+* R[X]) = e.toRingEquiv.toRingHom.comp
      (algebraMap R (MvPolynomial (Fin 1) R)) from RingHom.ext fun r => (e.commutes r).symm]
  exact (RingHom.IsStandardSmoothOfRelativeDimension.equiv e.toRingEquiv).comp h

theorem punct_smooth : (punctConst R).IsStandardSmoothOfRelativeDimension 1 :=
  (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Punctured R) (X * (1 - X) : R[X])).comp (line_smooth R)

theorem base_smooth : (baseConst R).IsStandardSmoothOfRelativeDimension 1 :=
  (RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway
    (Rᵣ := Base R) (X : R[X])).comp (line_smooth R)

/-- The identification of the quadratic cover with the two punctured lines is over `R`. -/
theorem product_over : (coverEquiv (Punctured R)).symm.toRingHom.comp
    ((punctConst (Punctured R)).comp (punctConst R)) = constY R := by
  apply RingHom.ext
  intro r
  exact atPunct_const ((iY R).comp (baseConst (Punctured R))) (tY R) (tY_unit R) (punctConst R r)

private theorem smooth_spec {A B : Type u} [CommRing A] [CommRing B] {n : ℕ}
    {f : A →+* B} (h : f.IsStandardSmoothOfRelativeDimension n) :
    SmoothOfRelativeDimension n (Spec.map (CommRingCat.ofHom f)) :=
  (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)).mpr
    (RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso f h)

theorem source_smooth_dim : SmoothOfRelativeDimension 2 (pY R) := by
  apply smooth_spec
  rw [← product_over R]
  exact (RingHom.IsStandardSmoothOfRelativeDimension.equiv (coverEquiv (Punctured R)).symm).comp
    ((punct_smooth (Punctured R)).comp (punct_smooth R))

theorem source_smooth : Smooth (pY R) := by
  have := source_smooth_dim R
  exact SmoothOfRelativeDimension.smooth 2 _

end Smooth

/-- The specified open in the original quotient. -/
def isoOpen : (XSpec R).Opens := PrimeSpectrum.basicOpen (uX R - 3)

private theorem iso_away {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) (a : A)
    (h : Function.Bijective (Localization.awayMap f a)) :
    IsIso (Spec.map (CommRingCat.ofHom f) ∣_ PrimeSpectrum.basicOpen a) := by
  apply (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
    (SpecMapRestrictBasicOpenIso (CommRingCat.ofHom f) a)).mpr
  have : IsIso (CommRingCat.ofHom (Localization.awayMap f a)) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr h
  change IsIso (Spec.map (CommRingCat.ofHom (Localization.awayMap f a)))
  infer_instance

theorem π_iso [IsDomain R] (h6 : IsUnit (6 : R)) : IsIso (π R ∣_ isoOpen R) := by
  have h : Function.Bijective (Localization.awayMap (ν R) (iX R (uCoord R - 3))) :=
    away_u_three R h6
  have he : iX R (uCoord R - 3) = uX R - 3 := by rw [map_sub, map_ofNat]; rfl
  rw [he] at h
  exact iso_away (ν R) (uX R - 3) h

theorem preimage_open : π R ⁻¹ᵁ isoOpen R = PrimeSpectrum.basicOpen (uY R - 3) := by
  have h := PrimeSpectrum.comap_basicOpen (ν R) (uX R - 3)
  rw [map_sub, ν_u, map_ofNat] at h
  exact h

/-- Set-theoretically `u=3` already forces `z=0`, even at non-closed points. -/
theorem complement_center : (isoOpen R : Set (XSpec R))ᶜ = PrimeSpectrum.zeroLocus (center R) := by
  apply Set.ext
  intro (x : PrimeSpectrum (XRing R))
  change ¬ (uX R - 3 ∉ x.asIdeal) ↔ (center R) ≤ x.asIdeal
  rw [not_not, center, Ideal.span_le, Set.insert_subset_iff,
    Set.singleton_subset_iff]
  refine ⟨fun h => ⟨h, x.isPrime.mem_of_pow_mem 2 ?_⟩, And.left⟩
  rw [equation]
  exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ h 2 (by decide))

theorem complement_jacobian [IsDomain R] (h6 : IsUnit (6 : R)) :
    (isoOpen R : Set (XSpec R))ᶜ = PrimeSpectrum.zeroLocus (jacobian R) := by
  rw [complement_center, ← PrimeSpectrum.zeroLocus_radical (jacobian R), radical_jacobian R h6]

section Birational

variable [IsDomain R]

private theorem punct_domain : IsDomain (Punctured R) := by
  open Polynomial in
    refine Localization.Away.isDomain (mul_ne_zero X_ne_zero ?_)
  intro h
  have he := congrArg (Polynomial.eval (0 : R)) h
  simp at he

private theorem domainY : IsDomain (YRing R) := by
  have := punct_domain R
  exact cover_domain (Punctured R)

private theorem dY_ne : uY R - 3 ≠ 0 := by
  have he : iY R (uCoord R - 3) = uY R - 3 := by rw [map_sub, map_ofNat]; rfl
  rw [← he]
  exact fun h => d_ne_zero R (congrArg QuadraticAlgebra.re h)

private theorem dense_basic {A : Type u} [CommRing A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    Dense (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
  apply (PrimeSpectrum.basicOpen a).isOpen.dense
  exact ⟨⟨⊥, inferInstance⟩, (PrimeSpectrum.mem_basicOpen _ _).mpr ha⟩

theorem dense_target (h6 : IsUnit (6 : R)) : Dense (isoOpen R : Set (XSpec R)) := by
  have := domainY R
  have : IsDomain (XRing R) := (surfaceEquiv R h6).injective.isDomain (surfaceEquiv R h6)
  have hd : uX R - 3 ≠ 0 := by
    intro he
    have hy := congrArg (ν R) he
    rw [map_sub, ν_u, map_ofNat, map_zero] at hy
    exact dY_ne R hy
  exact dense_basic hd

theorem dense_source : Dense (π R ⁻¹ᵁ isoOpen R : Set (YSpec R)) := by
  have := domainY R
  rw [preimage_open]
  exact dense_basic (dY_ne R)

/-- The partial isomorphism is the restriction of the given morphism. -/
def partialIso (h6 : IsUnit (6 : R)) : Scheme.PartialIso (YSpec R) (XSpec R) := by
  have := π_iso R h6
  exact ⟨_, dense_source R, _, dense_target R h6, asIso (π R ∣_ isoOpen R)⟩

theorem birational_over (h6 : IsUnit (6 : R)) : Scheme.BirationalOver (pY R) (pX R) := by
  refine ⟨partialIso R h6, ?_⟩
  change (π R ∣_ isoOpen R) ≫ (isoOpen R).ι ≫ pX R = (π R ⁻¹ᵁ isoOpen R).ι ≫ pY R
  rw [← Category.assoc, morphismRestrict_ι, Category.assoc, π_over]

end Birational

section Curve

open CategoryTheory.Limits

/-- Base change along a quotient is the quotient by the extended ideal. The two
surjections need not be presented literally as quotient maps. -/
private theorem pushout_quotients {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C]
    [CommRing D] (f : A →+* B) (q : A →+* C) (p : B →+* D) (g : C →+* D)
    (hq : Function.Surjective q) (hp : Function.Surjective p)
    (h : p.comp f = g.comp q) (hk : RingHom.ker p = Ideal.map f (RingHom.ker q)) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom q)
      (CommRingCat.ofHom p) (CommRingCat.ofHom g) := by
  have hw : CommRingCat.ofHom f ≫ CommRingCat.ofHom p =
      CommRingCat.ofHom q ≫ CommRingCat.ofHom g := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, h]
  have hd (s : PushoutCocone (CommRingCat.ofHom f) (CommRingCat.ofHom q)) :
      ∃ l : CommRingCat.of D ⟶ s.pt, CommRingCat.ofHom p ≫ l = s.inl := by
    have hs : s.inl.hom.comp f = s.inr.hom.comp q := congrArg CommRingCat.Hom.hom s.condition
    have hl : RingHom.ker p ≤ RingHom.ker s.inl.hom := by
      rw [hk, Ideal.map_le_iff_le_comap, RingHom.comap_ker, hs, ← RingHom.comap_ker]
      intro a ha
      rw [Ideal.mem_comap, RingHom.mem_ker.mp ha]
      exact zero_mem _
    exact ⟨CommRingCat.ofHom (p.liftOfSurjective hp ⟨s.inl.hom, hl⟩),
      CommRingCat.hom_ext (p.liftOfSurjective_comp hp ⟨s.inl.hom, hl⟩)⟩
  choose l hl using hd
  have cancel {U V : Type u} [CommRing U] [CommRing V] (r : U →+* V)
      (hr : Function.Surjective r) {T : CommRingCat.{u}} {a b : CommRingCat.of V ⟶ T}
      (he : CommRingCat.ofHom r ≫ a = CommRingCat.ofHom r ≫ b) : a = b := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    obtain ⟨y, rfl⟩ := hr x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) y
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw l hl ?_ ?_⟩⟩
  · intro s
    apply cancel q hq
    rw [← Category.assoc, ← hw, Category.assoc, hl, s.condition]
  · intro s m hm _
    exact cancel p hp (hm.trans (hl s).symm)

abbrev singularCurve := Spec (CommRingCat.of (Base R))
abbrev exceptionalCurve := Spec (CommRingCat.of (Punctured R))

def curveMap : exceptionalCurve R ⟶ singularCurve R := Spec.map (CommRingCat.ofHom (alongCurve R))

def curveInclusion (h6 : IsUnit (6 : R)) : singularCurve R ⟶ XSpec R :=
  Spec.map (CommRingCat.ofHom (restrictX R h6))

def exceptionalInclusion (h6 : IsUnit (6 : R)) : exceptionalCurve R ⟶ YSpec R :=
  Spec.map (CommRingCat.ofHom (restrictY R h6))

variable (h6 : IsUnit (6 : R))

theorem curve_closed : IsClosedImmersion (curveInclusion R h6) :=
  IsClosedImmersion.spec_of_surjective _ (restrictX_surjective R h6)

theorem exceptional_closed : IsClosedImmersion (exceptionalInclusion R h6) :=
  IsClosedImmersion.spec_of_surjective _ (restrictY_surjective R h6)

/-- The scheme-theoretic inverse image of the singular curve is the punctured `t`-line,
and its map to the `s`-line is exactly `s = t(1-t)`. -/
theorem exceptional_pullback : IsPullback (exceptionalInclusion R h6) (curveMap R)
    (π R) (curveInclusion R h6) := by
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (pushout_quotients (ν R) (restrictX R h6) (restrictY R h6) (alongCurve R)
      (restrictX_surjective R h6) (restrictY_surjective R h6) (on_curves R h6)
      (by rw [kernelY, kernelX, center_map]))

theorem curve_range : Set.range (curveInclusion R h6) = (isoOpen R : Set (XSpec R))ᶜ := by
  rw [complement_center, ← kernelX R h6]
  exact range_comap_of_surjective _ _ (restrictX_surjective R h6)

theorem curve_smooth_dim : SmoothOfRelativeDimension 1 (curveInclusion R h6 ≫ pX R) := by
  rw [curveInclusion, pX, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (restrictX R h6).comp (constX R) = baseConst R from RingHom.ext (restrictX_const R h6)]
  exact smooth_spec (base_smooth R)

theorem exceptional_smooth_dim : SmoothOfRelativeDimension 1 (exceptionalInclusion R h6 ≫ pY R) := by
  rw [exceptionalInclusion, pY, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (restrictY R h6).comp (constY R) = punctConst R from RingHom.ext (restrictY_const R h6)]
  exact smooth_spec (punct_smooth R)

theorem exceptional_reduced [IsDomain R] : AlgebraicGeometry.IsReduced (exceptionalCurve R) := by
  have := punct_domain R
  infer_instance

end Curve

section GeometricPoints

variable {R} {K : Type u} [Field K]

/-- Lifts of a geometric point as actual scheme morphisms over `X`. -/
def lifts (x : Spec (CommRingCat.of K) ⟶ XSpec R) :=
  {y : Spec (CommRingCat.of K) ⟶ YSpec R | y ≫ π R = x}

private theorem lifts_iff (x : Spec (CommRingCat.of K) ⟶ XSpec R)
    (y : Spec (CommRingCat.of K) ⟶ YSpec R) :
    y ∈ lifts x ↔ (Spec.preimage y).hom ∈ fibre (Spec.preimage x).hom := by
  change y ≫ π R = x ↔ ((Spec.preimage y).hom.comp (ν R)) = (Spec.preimage x).hom
  rw [← Spec.preimage_inj, Spec.preimage_comp, π, Spec.preimage_map]
  exact ⟨fun h => congrArg CommRingCat.Hom.hom h, fun h => CommRingCat.hom_ext h⟩

open scoped Classical in
/-- Exact count for `Spec K`-valued points, including the branch point. -/
theorem geometric_lifts [IsAlgClosed K] (h6 : IsUnit (6 : R))
    (x : Spec (CommRingCat.of K) ⟶ XSpec R) :
    (lifts x).ncard = if (Spec.preimage x).hom (uX R) = 3 ∧
      4 * (Spec.preimage x).hom (sX R) ≠ 1 then 2 else 1 := by
  refine Eq.trans ?_ (geometric_fibre h6 (Spec.preimage x).hom)
  apply Set.ncard_congr (fun y _ => (Spec.preimage y).hom)
  · exact fun y hy => (lifts_iff x y).mp hy
  · exact fun _ _ _ _ h => Spec.preimage_injective (CommRingCat.hom_ext h)
  · intro y hy
    have e : (Spec.preimage (Spec.map (CommRingCat.ofHom y))).hom = y := by
      rw [Spec.preimage_map]; rfl
    exact ⟨_, (lifts_iff x _).mpr (e.symm ▸ hy), e⟩

end GeometricPoints

section Chart

variable {R} {A : Type*} [CommRing A]

/-- If `(d,z)` has a regular generator, write `(d,z)=r(a,b)`. Then `[a:b]`
satisfies the homogeneous equation and `a` is a unit. This works over rings with
zero divisors as well. -/
theorem first_chart {a b c : A} (he : b ^ 2 = a ^ 2 * c)
    (h : (1 : A) ∈ Ideal.span {a, b}) : IsUnit a := by
  obtain ⟨m, n, hmn⟩ := Ideal.mem_span_pair.mp h
  apply isUnit_of_dvd_one
  refine ⟨m ^ 2 * a + 2 * m * n * b + n ^ 2 * a * c, ?_⟩
  calc
    1 = (m * a + n * b) ^ 2 := by rw [hmn, one_pow]
    _ = a * (m ^ 2 * a + 2 * m * n * b) + n ^ 2 * b ^ 2 := by ring
    _ = _ := by rw [he]; ring

private theorem principal_pair {d z c r : A} (he : z ^ 2 = d ^ 2 * c) (hr : IsRegular r)
    (hi : Ideal.span {d, z} = Ideal.span {r}) : IsRegular d ∧ d ∣ z := by
  have hd : d ∈ Ideal.span {r} := hi ▸ (Ideal.subset_span (Set.mem_insert d {z}))
  have hz : z ∈ Ideal.span {r} := hi ▸ (Ideal.subset_span (Set.mem_insert_of_mem d (Set.mem_singleton z)))
  have hg : r ∈ Ideal.span {d, z} := by rw [hi]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hd
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hz
  have hab : b ^ 2 = a ^ 2 * c := by
    rw [mul_pow, mul_pow, mul_assoc] at he
    exact (hr.pow 2).left he
  have ha : IsUnit a := by
    apply first_chart hab
    obtain ⟨m, n, hmn⟩ := Ideal.mem_span_pair.mp hg
    refine Ideal.mem_span_pair.mpr ⟨m, n, hr.left ?_⟩
    calc
      r * (m * a + n * b) = m * (r * a) + n * (r * b) := by ring
      _ = r * 1 := by rw [hmn, mul_one]
  exact ⟨hr.mul ha.isRegular, ha.mul_right_dvd.mpr (dvd_mul_right _ _)⟩

/-- Descent of the ratio `w=z/d` to `t=(1+w)/2`. -/
private theorem half_parameter {s w : A} (h2 : IsUnit (2 : A)) (hw : w ^ 2 = 1 - 4 * s) :
    ∃ t : A, t * (1 - t) = s ∧ 2 * t - 1 = w := by
  obtain ⟨t, ht⟩ := (h2.dvd : (2 : A) ∣ w + 1)
  have he : 2 * t - 1 = w := by rw [← ht, add_sub_cancel_right]
  refine ⟨t, (h2.mul h2).mul_right_inj.mp ?_, he⟩
  calc
    2 * 2 * (t * (1 - t)) = 1 - (2 * t - 1) ^ 2 := by ring
    _ = 2 * 2 * s := by rw [he, hw]; ring

theorem lift_ratio (h6 : IsUnit (6 : R)) (x : XRing R →+* A)
    (hd : IsRegular (x (uX R) - 3)) (hz : x (uX R) - 3 ∣ x (zX R)) :
    ∃! y : YRing R →+* A, y.comp (ν R) = x := by
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (two_unit R h6).map (x.comp (iX R))
  obtain ⟨w, hw⟩ := hz
  have he := point_eq x
  rw [hw, mul_pow] at he
  obtain ⟨t, ht, htw⟩ := half_parameter h2 ((hd.pow 2).left he)
  have hzt : (x (uX R) - 3) * (2 * t - 1) = x (zX R) := by rw [htw, ← hw]
  have hy := yAt_mem x t ht hzt
  refine ⟨_, hy, fun y' hy' => fibre_ext (x := x) hy' hy ?_⟩
  rw [yAt_t]
  exact h2.mul_right_inj.mp (sub_left_inj.mp (hd.left
    ((fibre_coordinates (x := x) (y := y') hy').2.trans hzt.symm)))

/-- Affine form of the universal property, with an arbitrary regular generator. -/
theorem lift_principal (h6 : IsUnit (6 : R)) (x : XRing R →+* A)
    (h : ∃ r : A, IsRegular r ∧ Ideal.map x (center R) = Ideal.span {r}) :
    ∃! y : YRing R →+* A, y.comp (ν R) = x := by
  obtain ⟨r, hr, hi⟩ := h
  rw [center, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_sub, map_ofNat] at hi
  have hh := principal_pair (point_eq x) hr hi
  exact lift_ratio h6 x hh.1 hh.2

end Chart

section Gluing

open TopCat.Presheaf TopologicalSpace Opposite

variable {T : Scheme.{u}}

private theorem ratio_near (d z : Γ(T, ⊤)) (x : T)
    (hz : T.presheaf.germ ⊤ x trivial d ∣ T.presheaf.germ ⊤ x trivial z) :
    ∃ (V : T.Opens) (_ : x ∈ V) (i : V ⟶ ⊤) (w : Γ(T, V)),
      T.presheaf.map i.op z = T.presheaf.map i.op d * w := by
  obtain ⟨v, hv⟩ := hz
  obtain ⟨U, hxU, w, rfl⟩ := T.presheaf.exists_germ_eq v
  let j : U ⟶ ⊤ := homOfLE le_top
  have he : T.presheaf.germ ⊤ x trivial z =
      T.presheaf.germ U x hxU (T.presheaf.map j.op d * w) := by
    rw [map_mul, germ_res_apply, hv]
  obtain ⟨V, hxV, i, k, hk⟩ := T.presheaf.germ_eq (U := ⊤) x trivial hxU _ _ he
  refine ⟨V, hxV, i, T.presheaf.map k.op w, ?_⟩
  rw [hk, map_mul, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    show j.op ≫ k.op = i.op from Subsingleton.elim _ _]

set_option backward.isDefEq.respectTransparency false in
/-- A denominator regular in every stalk allows local quotients to glue without
any affineness or reducedness hypothesis on the test scheme. -/
private theorem global_ratio (d z : Γ(T, ⊤))
    (h : ∀ x : T, IsRegular (T.presheaf.germ ⊤ x trivial d) ∧
      T.presheaf.germ ⊤ x trivial d ∣ T.presheaf.germ ⊤ x trivial z) :
    IsRegular d ∧ d ∣ z := by
  constructor
  · apply (Commute.isRegular_iff (fun b => mul_comm d b)).mpr
    intro a b he
    apply section_ext T.sheaf ⊤
    intro x hx
    apply (h x).1.left
    have e := congrArg (T.presheaf.germ ⊤ x hx) (show d * a = d * b from he)
    rw [map_mul, map_mul] at e
    exact e
  choose V hx i w hw using fun x => ratio_near d z x (h x).2
  have cover : (⊤ : T.Opens) ≤ iSup V := fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  have hlocal (x y : T) (hy : y ∈ V x) :
      T.presheaf.germ ⊤ y trivial d * T.presheaf.germ (V x) y hy (w x) =
        T.presheaf.germ ⊤ y trivial z := by
    rw [← germ_res_apply T.presheaf (i x) y hy d, ← map_mul, ← hw, germ_res_apply]
  have hc : IsCompatible T.sheaf.obj V w := by
    intro a b
    apply section_ext T.sheaf (V a ⊓ V b)
    rintro y ⟨ha, hb⟩
    rw [germ_res_apply, germ_res_apply]
    exact (h y).1.left ((hlocal a y ha).trans (hlocal b y hb).symm)
  obtain ⟨s, hs, -⟩ : ∃ s : Γ(T, ⊤), (∀ x, T.presheaf.map (i x).op s = w x) ∧ _ :=
    T.sheaf.existsUnique_gluing' V ⊤ i cover w hc
  refine ⟨s, T.sheaf.eq_of_locally_eq' V ⊤ i cover _ _ fun x => ?_⟩
  change T.presheaf.map (i x).op z = T.presheaf.map (i x).op (d * s)
  rw [map_mul, hs, hw]

end Gluing

section Universal

variable {R} {T : Scheme.{u}}

/-- Pull back the affine coordinates to global sections of any test scheme. -/
def coordinates {A : Type u} [CommRing A] (f : T ⟶ Spec (CommRingCat.of A)) : A →+* Γ(T, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ f.appTop).hom

private theorem coordinates_injective {A : Type u} [CommRing A] :
    Function.Injective (coordinates (T := T) (A := A)) := by
  intro f g h
  exact ext_to_Spec (CommRingCat.hom_ext h)

private theorem coordinates_surjective {A : Type u} [CommRing A] :
    Function.Surjective (coordinates (T := T) (A := A)) := by
  intro φ
  refine ⟨ΓSpec.adjunction.homEquiv T (.op (CommRingCat.of A)) (CommRingCat.ofHom φ).op, ?_⟩
  exact congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom φ))

private theorem coordinates_spec {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : T ⟶ Spec (CommRingCat.of B)) :
    coordinates (f ≫ Spec.map (CommRingCat.ofHom φ)) = (coordinates f).comp φ := by
  rw [coordinates, Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem coordinates_comp (f : T ⟶ YSpec R) :
    coordinates (f ≫ π R) = (coordinates f).comp (ν R) := coordinates_spec (ν R) f

/-- The inverse image of `(u-3,z)` is an effective Cartier divisor, expressed
by its defining ideal in every stalk. No global generator is required. -/
def CartierCenter (f : T ⟶ XSpec R) : Prop :=
  ∀ x : T, ∃ r : T.presheaf.stalk x, IsRegular r ∧
    Ideal.map ((T.presheaf.germ ⊤ x trivial).hom.comp (coordinates f)) (center R) = Ideal.span {r}

/-- The universal lifting property of the blow-up, for arbitrary test schemes. -/
theorem blowup_lift (h6 : IsUnit (6 : R)) (f : T ⟶ XSpec R) (hf : CartierCenter f) :
    ∃! g : T ⟶ YSpec R, g ≫ π R = f := by
  have h : IsRegular (coordinates f (uX R) - 3) ∧
      coordinates f (uX R) - 3 ∣ coordinates f (zX R) := by
    apply global_ratio
    intro x
    obtain ⟨r, hr, hi⟩ := hf x
    let q := (T.presheaf.germ ⊤ x trivial).hom.comp (coordinates f)
    rw [center, Ideal.map_span, Set.image_insert_eq, Set.image_singleton, map_sub, map_ofNat] at hi
    rw [map_sub, map_ofNat]
    exact principal_pair (point_eq q) hr hi
  obtain ⟨y, hy, hu⟩ := lift_ratio h6 (coordinates f) h.1 h.2
  obtain ⟨g, rfl⟩ := coordinates_surjective y
  refine ⟨g, coordinates_injective ((coordinates_comp g).trans hy), fun g' hg' => ?_⟩
  apply coordinates_injective
  exact hu _ ((coordinates_comp g').symm.trans (congrArg coordinates hg'))

private theorem coordinates_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    coordinates (Spec.map (CommRingCat.ofHom φ)) =
      (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp φ := by
  rw [coordinates, ← Scheme.ΓSpecIso_inv_naturality]
  rfl

private theorem affine_germ_inj {A : Type u} [CommRing A] [IsDomain A]
    (x : Spec (CommRingCat.of A)) :
    Function.Injective (((Spec (CommRingCat.of A)).presheaf.germ ⊤ x trivial).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom) :=
  (germ_injective_of_isIntegral _ x (show x ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)).comp
    (Scheme.ΓSpecIso (CommRingCat.of A)).symm.commRingCatIsoToRingEquiv.injective

/-- On the normalization the pullback ideal is principal, with generator `u-3`
regular at every point, including points of the exceptional curve. -/
theorem π_cartier [IsDomain R] : CartierCenter (π R) := by
  have := domainY R
  intro x
  let j := ((YSpec R).presheaf.germ ⊤ x trivial).hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of (YRing R))).inv.hom
  refine ⟨j (uY R - 3), isRegular_iff_ne_zero.mpr ?_, ?_⟩
  · exact fun h => dY_ne R (affine_germ_inj (A := YRing R) x (h.trans (map_zero j).symm))
  · have he : coordinates (π R) =
        (Scheme.ΓSpecIso (CommRingCat.of (YRing R))).inv.hom.comp (ν R) := coordinates_map _
    rw [he, ← RingHom.comp_assoc]
    change Ideal.map (j.comp (ν R)) (center R) = _
    rw [← Ideal.map_map, center_map, upstairs, Ideal.map_span, Set.image_singleton]

/-- Universal characterization of the blow-up of the given two-generator ideal.
The test objects are all schemes over `X` whose pullback ideal is Cartier. -/
structure IsCenterBlowup (p : T ⟶ XSpec R) : Prop where
  cartier : CartierCenter p
  universal : ∀ {S : Scheme.{u}} (f : S ⟶ XSpec R), CartierCenter f → ∃! g : S ⟶ T, g ≫ p = f

theorem π_blowup [IsDomain R] (h6 : IsUnit (6 : R)) : IsCenterBlowup (π R) :=
  ⟨π_cartier, fun f hf => blowup_lift h6 f hf⟩

/-- Any other representative of this universal property is uniquely isomorphic over `X`. -/
theorem IsCenterBlowup.unique_iso {S : Scheme.{u}} {p : T ⟶ XSpec R} {q : S ⟶ XSpec R}
    (hp : IsCenterBlowup p) (hq : IsCenterBlowup q) : ∃! e : T ≅ S, e.hom ≫ q = p := by
  obtain ⟨a, ha, hu⟩ := hq.universal p hp.cartier
  obtain ⟨b, hb, -⟩ := hp.universal q hq.cartier
  have hab : a ≫ b = 𝟙 T := (hp.universal p hp.cartier).unique
    (by rw [Category.assoc, hb, ha]) (Category.id_comp _)
  have hba : b ≫ a = 𝟙 S := (hq.universal q hq.cartier).unique
    (by rw [Category.assoc, ha, hb]) (Category.id_comp _)
  exact ⟨⟨a, b, hab, hba⟩, ha, fun e he => Iso.ext (hu e.hom he)⟩

end Universal

section NormalLocus

private theorem normal_affine_stalk {A : Type u} [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
    (x : Spec (CommRingCat.of A)) :
    IsIntegrallyClosed ((Spec (CommRingCat.of A)).presheaf.stalk x) := by
  let P : Ideal A := x.asIdeal
  have : P.IsPrime := x.isPrime
  have : IsIntegrallyClosed (Localization.AtPrime P) :=
    isIntegrallyClosed_of_isLocalization _ _ P.primeCompl_le_nonZeroDivisors
  exact IsIntegrallyClosed.of_equiv (Spec.stalkIso (CommRingCat.of A) x).symm.commRingCatIsoToRingEquiv

private theorem normal_of_iso_open {X Y : Scheme.{u}} (f : Y ⟶ X) (V : X.Opens)
    (hf : IsIso (f ∣_ V)) (hn : ∀ y : Y, IsIntegrallyClosed (Y.presheaf.stalk y))
    (x : X) (hx : x ∈ V) : IsIntegrallyClosed (X.presheaf.stalk x) := by
  let g : V.toScheme ⟶ Y := inv (f ∣_ V) ≫ (f ⁻¹ᵁ V).ι
  have : IsOpenImmersion g := by unfold g; infer_instance
  let a : V.toScheme := ⟨x, hx⟩
  have := hn (g a)
  have : IsIntegrallyClosed (V.toScheme.presheaf.stalk a) :=
    IsIntegrallyClosed.of_equiv (asIso (g.stalkMap a)).commRingCatIsoToRingEquiv
  exact IsIntegrallyClosed.of_equiv (asIso (V.ι.stalkMap a)).symm.commRingCatIsoToRingEquiv

variable [IsDomain R] [IsIntegrallyClosed R] (h6 : IsUnit (6 : R))

include h6 in
theorem source_stalk_normal (y : YSpec R) : IsIntegrallyClosed ((YSpec R).presheaf.stalk y) := by
  have := (surface_normalization R h6).normalDomain
  have := (surface_normalization R h6).normal
  exact normal_affine_stalk (A := YRing R) y

/-- Exact normality locus, in terms of the local rings of the scheme itself. -/
theorem normal_iff (x : XSpec R) (h6 : IsUnit (6 : R)) :
    IsIntegrallyClosed ((XSpec R).presheaf.stalk x) ↔ x ∈ isoOpen R := by
  refine ⟨fun hn => ?_, normal_of_iso_open (π R) _ (π_iso R h6) (source_stalk_normal R h6) x⟩
  by_contra hx
  have hc : x ∈ (isoOpen R : Set (XSpec R))ᶜ := hx
  rw [complement_center] at hc
  have hp : center R ≤ x.asIdeal := hc
  have : x.asIdeal.IsPrime := x.isPrime
  exact Dimension.nonnormal_at_center R h6 x.asIdeal hp
    (IsIntegrallyClosed.of_equiv (Spec.stalkIso (CommRingCat.of (XRing R)) x).commRingCatIsoToRingEquiv)

include h6 in
/-- No larger open admits an isomorphism with its inverse image. -/
theorem maximal_iso_open (V : (XSpec R).Opens) (hv : IsIso (π R ∣_ V)) : V ≤ isoOpen R := by
  intro x hx
  exact (normal_iff R x h6).mp (normal_of_iso_open (π R) V hv (source_stalk_normal R h6) x hx)

omit [IsIntegrallyClosed R] in
/-- The complement of the reduced Jacobian locus is smooth of relative dimension two. -/
theorem smooth_off_center (h6 : IsUnit (6 : R)) :
    SmoothOfRelativeDimension 2 ((isoOpen R).ι ≫ pX R) := by
  have := π_iso R h6
  rw [← IsIso.inv_hom_id_assoc (π R ∣_ isoOpen R) ((isoOpen R).ι ≫ pX R),
    morphismRestrict_ι_assoc, π_over, ← Category.assoc]
  have := source_smooth_dim R
  exact smoothOfRelativeDimension_comp 0 2 _ _

end NormalLocus

/-- The normalization as a resolution over the indicated ground scheme. In
particular the isomorphism open is exactly the locus of normal local rings. -/
structure ResolutionFacts (h6 : IsUnit (6 : R)) : Prop where
  normalization : SurfaceFacts R
  integralSource : AlgebraicGeometry.IsIntegral (YSpec R)
  integralTarget : AlgebraicGeometry.IsIntegral (XSpec R)
  over : π R ≫ pX R = pY R
  finite : IsFinite (π R)
  proper : IsProper (π R)
  surjective : Surjective (π R)
  smoothSource : SmoothOfRelativeDimension 2 (pY R)
  denseSource : Dense (π R ⁻¹ᵁ isoOpen R : Set (YSpec R))
  denseTarget : Dense (isoOpen R : Set (XSpec R))
  iso : IsIso (π R ∣_ isoOpen R)
  birational : Scheme.BirationalOver (pY R) (pX R)
  smoothOpen : SmoothOfRelativeDimension 2 ((isoOpen R).ι ≫ pX R)
  complement : (isoOpen R : Set (XSpec R))ᶜ = PrimeSpectrum.zeroLocus (jacobian R)
  normalLocus : ∀ x : XSpec R, IsIntegrallyClosed ((XSpec R).presheaf.stalk x) ↔ x ∈ isoOpen R
  centerClosed : IsClosedImmersion (curveInclusion R h6)
  centerRange : Set.range (curveInclusion R h6) = (isoOpen R : Set (XSpec R))ᶜ
  centerSmooth : SmoothOfRelativeDimension 1 (curveInclusion R h6 ≫ pX R)
  exceptionalClosed : IsClosedImmersion (exceptionalInclusion R h6)
  exceptionalPullback : IsPullback (exceptionalInclusion R h6) (curveMap R) (π R) (curveInclusion R h6)
  exceptionalReduced : AlgebraicGeometry.IsReduced (exceptionalCurve R)
  exceptionalSmooth : SmoothOfRelativeDimension 1 (exceptionalInclusion R h6 ≫ pY R)
  blowup : IsCenterBlowup (π R)

/-- Works in particular for the arithmetic base and for fields with `6` invertible. -/
theorem resolution [IsDomain R] [IsIntegrallyClosed R] (h6 : IsUnit (6 : R)) :
    ResolutionFacts R h6 := by
  have norm := surface_normalization R h6
  have := norm.normalDomain
  have := norm.domain
  exact ⟨norm, inferInstance, inferInstance, π_over R, π_finite R, π_proper R, π_surjective R h6,
    source_smooth_dim R, dense_source R, dense_target R h6, π_iso R h6, birational_over R h6,
    smooth_off_center R h6, complement_jacobian R h6, fun x => normal_iff R x h6,
    curve_closed R h6, curve_range R h6, curve_smooth_dim R h6, exceptional_closed R h6,
    exceptional_pullback R h6, exceptional_reduced R, exceptional_smooth_dim R h6, π_blowup h6⟩

theorem six_invertible : IsUnit (6 : Sixth) := by
  simpa using IsLocalization.Away.algebraMap_isUnit (S := Sixth) (6 : ℤ)

/-- The surface and resolution of Theorem 7.1 over `ℤ[1/6]`, unconditionally. -/
theorem section_seven_resolution : ResolutionFacts Sixth six_invertible := by
  have hn : (6 : ℤ) ≠ 0 := by norm_num
  have : IsDomain Sixth := Localization.Away.isDomain hn
  have : IsIntegrallyClosed Sixth := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hn)
  exact resolution Sixth six_invertible

end Q478.Branch.Surface.Resolution
