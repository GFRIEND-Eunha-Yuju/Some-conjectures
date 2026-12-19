import Q478.SurfaceResolution
import Q478.LegendreProduct
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-!
# The complex fibre and the product period map of the surface in §7

We verify the base change squares on all commutative rings, including nonreduced
ones. The analytic point spaces are the relative analytifications `Scheme.Hom.An`
with their existing topology and plots. The coordinates are evaluations of the
functions in the localized hypersurface and its finite normalization.
-/

noncomputable section

namespace Q478.Branch.Surface.Fibre

open Crossing Resolution CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open OAI.NumberTheory.Transcendence.Analytic
open Q478.Twelve.LegendreProduct Q478.Twelve.LegendreProduct.Surface
open Filter Topology

set_option maxHeartbeats 800000

section Evaluation

variable {R A : Type} [CommRing R] [CommRing A]

/-- Evaluate every function of the localized hypersurface. -/
def evalX (f : R →+* A) (s u z : A) (hs : IsUnit s) (hu : IsUnit (u * (1-u)))
    (he : z^2 = (u-3)^2 * (1-4*s)) : XRing R →+* A :=
  xLift _ _ (atBase (atPunct f u hu) s hs) z (by
    change z^2 = (atBase _ s hs) (baseConst _ (tCoord R) - 3) ^ 2 * _
    rw [map_sub, map_ofNat, atBase_const, atPunct_t, atBase_s, he])

variable (f : R →+* A) (s u z : A) (hs : IsUnit s) (hu : IsUnit (u * (1-u)))
    (he : z^2 = (u-3)^2 * (1-4*s))

@[simp] theorem evalX_const (r : R) : evalX f s u z hs hu he (constX R r) = f r := by
  rw [evalX, constX, RingHom.comp_apply, iX, xLift_scalar, constB, RingHom.comp_apply,
    atBase_const, atPunct_const]

@[simp] theorem evalX_s : evalX f s u z hs hu he (sX R) = s := by
  rw [evalX, sX, iX, xLift_scalar, atBase_s]

@[simp] theorem evalX_u : evalX f s u z hs hu he (uX R) = u := by
  rw [evalX, uX, iX, xLift_scalar]
  exact (atBase_const ..).trans (atPunct_t ..)

@[simp] theorem evalX_z : evalX f s u z hs hu he (zX R) = z := xLift_z ..

/-- The two punctured-line coordinates give a map on the full normalization. -/
def evalY (f : R →+* A) (t u : A) (ht : IsUnit (t * (1-t))) (hu : IsUnit (u * (1-u))) :
    YRing R →+* A :=
  yLift _ (atBase (atPunct f u hu) (t * (1-t)) ht) t (atBase_s ..).symm

variable (t : A) (ht : IsUnit (t * (1-t)))

@[simp] theorem evalY_const (r : R) : evalY f t u ht hu (constY R r) = f r := by
  rw [evalY, constY, RingHom.comp_apply, iY, yLift_scalar, constB, RingHom.comp_apply,
    atBase_const, atPunct_const]

@[simp] theorem evalY_u : evalY f t u ht hu (uY R) = u := by
  rw [evalY, uY, iY, yLift_scalar]
  exact (atBase_const ..).trans (atPunct_t ..)

@[simp] theorem evalY_t : evalY f t u ht hu (tY R) = t := yLift_t ..

theorem unit_uY (R : Type) [CommRing R] : IsUnit (uY R * (1-uY R)) := by
  simpa only [map_mul, map_sub, map_one, ν_u] using (uX_unit R).map (ν R)

private theorem map_unit (g : R →+* A) {a : R} (h : IsUnit (a * (1-a))) :
    IsUnit (g a * (1-g a)) := by
  simpa only [map_mul, map_sub, map_one] using h.map g

end Evaluation

section BaseChange

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

def changeX : XRing R →+* XRing S :=
  evalX ((constX S).comp f) _ _ _ (sX_unit S) (uX_unit S) (equation S)

def changeY : YRing R →+* YRing S :=
  evalY ((constY S).comp f) _ _ (tY_unit S) (unit_uY S)

private theorem affine_square {B D : Type} [CommRing B] [CommRing D]
    (i : R →+* B) (j : S →+* D) (g : B →+* D) (w : g.comp i = j.comp f)
    (h : ∀ (A : Type) [CommRing A] (b : B →+* A) (s : S →+* A), b.comp i = s.comp f →
       ∃! d : D →+* A, d.comp g = b ∧ d.comp j = s) :
    IsPullback (Sp.map g) (Sp.map j) (Sp.map i) (Sp.map f) := by
  apply isPullback_SpecMap_of_isPushout
  have hw : CommRingCat.ofHom i ≫ CommRingCat.ofHom g =
      CommRingCat.ofHom f ≫ CommRingCat.ofHom j := by
    rw [← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, w]
  have hd (c : PushoutCocone (CommRingCat.ofHom i) (CommRingCat.ofHom f)) :=
    h c.pt c.inl.hom c.inr.hom (congrArg CommRingCat.Hom.hom c.condition)
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk hw (fun c => CommRingCat.ofHom (hd c).choose)
    (fun c => CommRingCat.hom_ext (hd c).choose_spec.1.1)
    (fun c => CommRingCat.hom_ext (hd c).choose_spec.1.2) ?_⟩⟩
  intro c m hm hn
  exact CommRingCat.hom_ext ((hd c).choose_spec.2 m.hom
    ⟨congrArg CommRingCat.Hom.hom hm, congrArg CommRingCat.Hom.hom hn⟩)

/-- The localized equation commutes with arbitrary extension of scalars. -/
theorem baseChangeX : IsPullback (Sp.map (changeX f)) (pX S) (pX R) (Sp.map f) := by
  refine affine_square f (constX R) (constX S) (changeX f)
    (RingHom.ext fun r => evalX_const _ _ _ _ (sX_unit S) (uX_unit S) (equation S) r) ?_
  intro A _ b a hab
  have he := congrArg b (equation R)
  simp only [map_pow, map_mul, map_sub, map_one, map_ofNat] at he
  refine ⟨evalX a _ _ _ ((sX_unit R).map b) (map_unit b (uX_unit R)) he, ⟨?_, ?_⟩, ?_⟩
  · apply x_ext
    · intro r
      simpa only [changeX, RingHom.comp_apply, evalX_const] using (DFunLike.congr_fun hab r).symm
    all_goals simp only [changeX, RingHom.comp_apply, evalX_s, evalX_u, evalX_z]
  · exact RingHom.ext fun r => evalX_const a _ _ _ _ _ he r
  · rintro d ⟨hd, ha⟩
    apply x_ext
    · intro r
      rw [evalX_const]; exact DFunLike.congr_fun ha r
    · simpa only [changeX, RingHom.comp_apply, evalX_s] using DFunLike.congr_fun hd (sX R)
    · simpa only [changeX, RingHom.comp_apply, evalX_u] using DFunLike.congr_fun hd (uX R)
    · simpa only [changeX, RingHom.comp_apply, evalX_z] using DFunLike.congr_fun hd (zX R)

/-- The same statement for the two punctured lines in the resolution. -/
theorem baseChangeY : IsPullback (Sp.map (changeY f)) (pY S) (pY R) (Sp.map f) := by
  refine affine_square f (constY R) (constY S) (changeY f)
    (RingHom.ext fun r => evalY_const ..) ?_
  intro A _ b a hab
  refine ⟨evalY a _ _ (map_unit b (tY_unit R)) (map_unit b (unit_uY R)), ⟨?_, ?_⟩, ?_⟩
  · apply y_ext
    · intro r
      simpa only [changeY, RingHom.comp_apply, evalY_const] using (DFunLike.congr_fun hab r).symm
    all_goals simp only [changeY, RingHom.comp_apply, evalY_u, evalY_t]
  · exact RingHom.ext fun r => evalY_const ..
  · rintro d ⟨hd, ha⟩
    apply y_ext
    · intro r
      rw [evalY_const]; exact DFunLike.congr_fun ha r
    · simpa only [changeY, RingHom.comp_apply, evalY_u] using DFunLike.congr_fun hd (uY R)
    · simpa only [changeY, RingHom.comp_apply, evalY_t] using DFunLike.congr_fun hd (tY R)

theorem change_π : Sp.map (changeY f) ≫ π R = π S ≫ Sp.map (changeX f) := by
  change Sp.map _ ≫ Sp.map (ν R) = Sp.map (ν S) ≫ Sp.map _
  rw [← Sp.map_comp, ← Sp.map_comp]
  congr 1
  apply x_ext <;> simp [changeX, changeY, map_ofNat]

/-- The actual morphism obtained by base changing the finite normalization. -/
theorem baseChangeπ : IsPullback (Sp.map (changeY f)) (π S) (π R) (Sp.map (changeX f)) := by
  refine IsPullback.of_bot ?_ (change_π f) (baseChangeX f)
  rw [π_over, π_over]
  exact baseChangeY f

end BaseChange

/-- The structural map from the arithmetic base to the complex numbers. -/
def complexBase : Sixth →+* ℂ :=
  IsLocalization.Away.lift (6 : ℤ) (g := Int.castRingHom ℂ) (by norm_num)

theorem sixComplex : IsUnit (6 : ℂ) := by norm_num

theorem complex_resolution : ResolutionFacts ℂ sixComplex := resolution ℂ sixComplex

theorem complex_dim : ringKrullDim (XRing ℂ) = 2 ∧ ringKrullDim (YRing ℂ) = 2 := by
  rw [Dimension.surface_dim ℂ sixComplex, Dimension.normalization_dim ℂ sixComplex,
    ringKrullDim_eq_zero_of_field]
  norm_num

section Points

abbrev XAn := (pX ℂ).An (Sp.pt (RingHom.id ℂ))
abbrev YAn := (pY ℂ).An (Sp.pt (RingHom.id ℂ))

/-- Complex points over the given embedding of the original arithmetic base. -/
def arithmeticX : XAn ≃ₜ (pX Sixth).An (Sp.pt complexBase) :=
  (baseChangeX complexBase).anHomeomorph (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])

def arithmeticY : YAn ≃ₜ (pY Sixth).An (Sp.pt complexBase) :=
  (baseChangeY complexBase).anHomeomorph (by rw [Sp.map_pt, Sp.toRingHom_pt, RingHom.id_comp])

/-- Functorial analytification of the finite morphism. -/
def normalize : YAn → XAn := (π ℂ).an (π_over ℂ)

theorem arithmetic_naturality (y : YAn) :
    arithmeticX (normalize y) = (π Sixth).an (π_over Sixth) (arithmeticY y) := by
  apply Subtype.ext
  change (Sp.map (changeX complexBase)).pt ((π ℂ).pt y.val) =
    (π Sixth).pt ((Sp.map (changeY complexBase)).pt y.val)
  rw [← Scheme.pt.pt_comp, ← Scheme.pt.pt_comp, change_π]

private theorem valid_unit (x : ℂ) : Valid x ↔ IsUnit (x * (1-x)) := by
  rw [isUnit_iff_ne_zero, mul_ne_zero_iff, sub_ne_zero]
  exact and_congr_right fun _ => ne_comm

private theorem scalar {A : Type} [CommRing A] (i : ℂ →+* A)
    (x : (Sp.map i).An (Sp.pt (RingHom.id ℂ))) (r : ℂ) : x.val.toRingHom (i r) = r := by
  have h : (Sp.map i).pt x.val = Sp.pt (RingHom.id ℂ) := x.property
  rw [Sp.map_pt] at h
  exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective h) r

/-- The map from a scheme point to `(s,u,z)` lands on exactly the open in §7. -/
def coordsX (x : XAn) : X := by
  let g := x.val.toRingHom
  refine ⟨(g (sX ℂ), g (uX ℂ), g (zX ℂ)), ((sX_unit ℂ).map g).ne_zero,
    (valid_unit _).mpr (map_unit g (uX_unit ℂ)), ?_⟩
  simpa only [map_pow, map_mul, map_sub, map_ofNat, map_one] using congrArg g (equation ℂ)

def coordsY (y : YAn) : Y :=
  ⟨(y.val.toRingHom (tY ℂ), y.val.toRingHom (uY ℂ)),
    (valid_unit _).mpr (map_unit _ (tY_unit ℂ)), (valid_unit _).mpr (map_unit _ (unit_uY ℂ))⟩

def pointX (p : X) : XAn := by
  let g := evalX (RingHom.id ℂ) p.val.1 p.val.2.1 p.val.2.2
    (isUnit_iff_ne_zero.mpr p.property.1) ((valid_unit _).mp p.property.2.1) p.property.2.2
  refine ⟨Sp.pt g, ?_⟩
  change (Sp.map (constX ℂ)).pt _ = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun r => evalX_const _ _ _ _ _ _ p.property.2.2 r)

def pointY (p : Y) : YAn := by
  let g := evalY (RingHom.id ℂ) p.val.1 p.val.2
    ((valid_unit _).mp p.property.1) ((valid_unit _).mp p.property.2)
  refine ⟨Sp.pt g, ?_⟩
  change (Sp.map (constY ℂ)).pt _ = _
  rw [Sp.map_pt, Sp.toRingHom_pt]
  exact congrArg Sp.pt (RingHom.ext fun r => evalY_const ..)

/-- All `ℂ`-points of the base-changed scheme, including the conductor. -/
def xEquiv : XAn ≃ X where
  toFun := coordsX
  invFun := pointX
  left_inv x := by
    apply Subtype.ext
    apply Sp.ptEquiv.injective
    change (pointX (coordsX x)).val.toRingHom = x.val.toRingHom
    simp only [pointX, Sp.toRingHom_pt]
    apply x_ext
    · intro r
      rw [evalX_const, scalar (constX ℂ) x]; rfl
    all_goals simp only [evalX_s, evalX_u, evalX_z]; rfl
  right_inv p := by
    apply Subtype.ext
    simp only [coordsX, pointX, Sp.toRingHom_pt, evalX_s, evalX_u, evalX_z]

def yEquiv : YAn ≃ Y where
  toFun := coordsY
  invFun := pointY
  left_inv y := by
    apply Subtype.ext
    apply Sp.ptEquiv.injective
    change (pointY (coordsY y)).val.toRingHom = y.val.toRingHom
    simp only [pointY, Sp.toRingHom_pt]
    apply y_ext
    · intro r
      rw [evalY_const, scalar (constY ℂ) y]; rfl
    all_goals simp only [evalY_u, evalY_t]; rfl
  right_inv p := by
    apply Subtype.ext
    simp only [coordsY, pointY, Sp.toRingHom_pt, evalY_u, evalY_t]

/-- In these coordinates the actual analytified morphism is precisely the paper's
parametrization, with the specified sign of `z`. -/
theorem normalize_coords (y : YAn) : (coordsX (normalize y)).val = resolve (coordsY y).val := by
  change ((Sp.map (ν ℂ) |>.pt y.val).toRingHom (sX ℂ),
    (Sp.map (ν ℂ) |>.pt y.val).toRingHom (uX ℂ), (Sp.map (ν ℂ) |>.pt y.val).toRingHom (zX ℂ)) = _
  simp only [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply, ν_s, ν_u, ν_z,
    map_mul, map_sub, map_one, map_ofNat]
  rfl

/-- The local ring at a complex point is normal precisely off `u = 3`. -/
theorem normal_at (x : XAn) : IsIntegrallyClosed ((XSpec ℂ).presheaf.stalk x.val.support) ↔
    (coordsX x).val.2.1 ≠ 3 := by
  rw [complex_resolution.normalLocus]
  change x.val.support ∈ PrimeSpectrum.basicOpen (uX ℂ - 3) ↔ _
  rw [Sp.complex_support_mem, map_sub, map_ofNat, sub_ne_zero]
  rfl

theorem nonnormal_iff (x : XAn) : ¬ IsIntegrallyClosed ((XSpec ℂ).presheaf.stalk x.val.support) ↔
    (coordsX x).val.2.1 = 3 ∧ (coordsX x).val.2.2 = 0 := by
  rw [normal_at, not_not]
  refine ⟨fun h => ⟨h, ?_⟩, And.left⟩
  have e := (coordsX x).property.2.2
  simpa [h] using e

end Points

section AnalyticCoordinates

variable {T : Type} [TopologicalSpace T] [Plots T] {p : T} {A : Type} [CommRing A]

private theorem reg_poly (g : T → Polynomial A →+* ℂ)
    (hc : ∀ a, RegAt .hol (fun x => g x (Polynomial.C a)) p)
    (hv : RegAt .hol (fun x => g x Polynomial.X) p) (r : Polynomial A) :
    RegAt .hol (fun x => g x r) p := by
  induction r using Polynomial.induction_on' with
  | add r s hr hs => simp only [map_add]; exact hr.add hs
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact (hc a).mul (hv.pow n)

/-- A denominator in the localized model is a unit at every complex point. -/
private theorem reg_open (d : Polynomial A) (g : T → Localization.Away d →+* ℂ)
    (hc : ∀ a, RegAt .hol (fun x => g x (algebraMap _ _ (Polynomial.C a : Polynomial A))) p)
    (hv : RegAt .hol (fun x => g x (algebraMap _ _ (Polynomial.X : Polynomial A))) p)
    (r : Localization.Away d) : RegAt .hol (fun x => g x r) p := by
  obtain ⟨⟨a,b⟩, e⟩ := IsLocalization.surj (Submonoid.powers d) r
  have h := reg_poly (fun x => (g x).comp (algebraMap (Polynomial A) (Localization.Away d))) hc hv
  have hu (x : T) := ((IsLocalization.map_units (Localization.Away d) b).map (g x)).ne_zero
  refine ((h a).div (h b.val) (hu p)).congr (Eventually.of_forall fun x => ?_)
  apply (div_eq_iff (hu x)).mpr
  exact (congrArg (g x) e).symm.trans (map_mul _ _ _)

private theorem reg_coeff (g : T → Coeff ℂ →+* ℂ)
    (hc : ∀ a, RegAt .hol (fun x => g x (constB ℂ a)) p)
    (hs : RegAt .hol (fun x => g x (sCoord (Punctured ℂ))) p)
    (hu : RegAt .hol (fun x => g x (uCoord ℂ)) p) (r : Coeff ℂ) :
    RegAt .hol (fun x => g x r) p := by
  refine reg_open Polynomial.X g ?_ hs r
  exact reg_open (Polynomial.X * (1-Polynomial.X))
    (fun x => (g x).comp (baseConst (Punctured ℂ))) hc hu

private theorem reg_X (g : T → XRing ℂ →+* ℂ)
    (hc : ∀ a, RegAt .hol (fun x => g x (constX ℂ a)) p)
    (hs : RegAt .hol (fun x => g x (sX ℂ)) p) (hu : RegAt .hol (fun x => g x (uX ℂ)) p)
    (hz : RegAt .hol (fun x => g x (zX ℂ)) p) (r : XRing ℂ) :
    RegAt .hol (fun x => g x r) p := by
  induction r using AdjoinRoot.induction_on with
  | ih r =>
    exact reg_poly (fun x => (g x).comp (AdjoinRoot.mk _))
      (reg_coeff (fun x => (g x).comp (iX ℂ)) hc hs hu) hz r

private theorem reg_Y (g : T → YRing ℂ →+* ℂ)
    (hc : ∀ a, RegAt .hol (fun x => g x (constY ℂ a)) p)
    (ht : RegAt .hol (fun x => g x (tY ℂ)) p) (hu : RegAt .hol (fun x => g x (uY ℂ)) p)
    (r : YRing ℂ) : RegAt .hol (fun x => g x r) p := by
  have hs : RegAt .hol (fun x => g x (iY ℂ (sCoord (Punctured ℂ)))) p := by
    rw [show iY ℂ (sCoord _) = tY ℂ * (1 - tY ℂ) from (t_relation _).symm]
    simp only [map_mul, map_sub, map_one]
    exact ht.mul (regAt_const.sub ht)
  have h := reg_coeff (fun x => (g x).comp (iY ℂ)) hc hs hu
  have e : r = iY ℂ r.re + iY ℂ r.im * tY ℂ := by ext <;> simp [tY, t, iY]
  rw [e]
  simp only [map_add, map_mul]
  exact (h r.re).add ((h r.im).mul ht)

theorem hol_coordsX (x : XAn) : RegAt .hol coordsX x := by
  have h (r : XRing ℂ) : RegAt .hol (fun q : XAn => q.val.toRingHom r) x :=
    (Sp.regAt_toRingHom_apply x.val r).comp regAt_subtype_val
  exact regAt_subtype.mpr ((h (sX ℂ)).prodMk ((h (uX ℂ)).prodMk (h (zX ℂ))))

theorem hol_coordsY (y : YAn) : RegAt .hol coordsY y := by
  have h (r : YRing ℂ) : RegAt .hol (fun q : YAn => q.val.toRingHom r) y :=
    (Sp.regAt_toRingHom_apply y.val r).comp regAt_subtype_val
  exact regAt_subtype.mpr ((h (tY ℂ)).prodMk (h (uY ℂ)))

theorem hol_pointX (x : X) : RegAt .hol pointX x := by
  rw [regAt_subtype, Sp.regAt_point_iff, regAt_pi']
  refine Eventually.of_forall fun q => reg_X (fun p => (pointX p).val.toRingHom) ?_ ?_ ?_ ?_
  · intro a
    exact regAt_const.congr (Eventually.of_forall fun p => (scalar (constX ℂ) (pointX p) a).symm)
  all_goals simp only [pointX, Sp.toRingHom_pt, evalX_s, evalX_u, evalX_z]
  · exact regAt_subtype_val.fst
  · exact regAt_subtype_val.snd.fst
  · exact regAt_subtype_val.snd.snd

theorem hol_pointY (y : Y) : RegAt .hol pointY y := by
  rw [regAt_subtype, Sp.regAt_point_iff, regAt_pi']
  refine Eventually.of_forall fun q => reg_Y (fun p => (pointY p).val.toRingHom) ?_ ?_ ?_
  · intro a
    exact regAt_const.congr (Eventually.of_forall fun p => (scalar (constY ℂ) (pointY p) a).symm)
  all_goals simp only [pointY, Sp.toRingHom_pt, evalY_t, evalY_u]
  · exact regAt_subtype_val.fst
  · exact regAt_subtype_val.snd

def xHomeo : XAn ≃ₜ X :=
  ⟨xEquiv, continuous_iff_continuousAt.mpr fun x => (hol_coordsX x).continuousAt,
    continuous_iff_continuousAt.mpr fun x => (hol_pointX x).continuousAt⟩

def yHomeo : YAn ≃ₜ Y :=
  ⟨yEquiv, continuous_iff_continuousAt.mpr fun y => (hol_coordsY y).continuousAt,
    continuous_iff_continuousAt.mpr fun y => (hol_pointY y).continuousAt⟩

/-- Global charts for the existing analytic plots, with no new topology on points. -/
def xChart : Chart XAn X := RegChart.ofHomeomorph xHomeo hol_coordsX hol_pointX

def yChart : Chart YAn Y := RegChart.ofHomeomorph yHomeo hol_coordsY hol_pointY

end AnalyticCoordinates

section Period

open scoped Classical in
/-- Two points over the conductor except for the unique ramification value.
This counts points on the relative analytification. -/
theorem normalize_count (x : XAn) :
    {y : YAn | normalize y = x}.ncard =
      if (coordsX x).val.2.1 = 3 ∧ 4 * (coordsX x).val.1 ≠ 1 then 2 else 1 := by
  refine Eq.trans ?_ (geometric_lifts sixComplex x.val.hom)
  apply Set.ncard_congr (fun y _ => y.val.hom)
  · intro y hy
    exact congrArg (fun p : XAn => p.val.hom) (show normalize y = x from hy)
  · exact fun _ _ _ _ h => Subtype.ext (Scheme.pt.ext h)
  · intro z hz
    have h : (π ℂ).pt (⟨z⟩ : (YSpec ℂ).pt ℂ) = x.val := Scheme.pt.ext hz
    have h' : (pY ℂ).pt (⟨z⟩ : (YSpec ℂ).pt ℂ) = Sp.pt (RingHom.id ℂ) := by
      rw [← π_over, Scheme.pt.pt_comp, h, x.property]
    exact ⟨⟨⟨z⟩,h'⟩, Subtype.ext h, rfl⟩

/-- The period quotient of two independently marked, unordered elliptic factors. -/
def period (x : XAn) : Target 2 := periodMap (coordsX x).val

theorem period_normalize (y : YAn) : period (normalize y) =
    productPeriod ![y.val.toRingHom (tY ℂ), y.val.toRingHom (uY ℂ)] := by
  rw [period, normalize_coords, period_resolve]
  rfl

theorem period_continuous : Continuous period :=
  continuous_period.domRestrict.comp xHomeo.continuous

theorem finite_period (q : Target 2) : {x : XAn | period x = q}.Finite := by
  have hi : Function.Injective (fun x : XAn => (coordsX x).val) :=
    Subtype.val_injective.comp xEquiv.injective
  exact ((finite_fibers q).preimage hi.injOn).subset fun x h => ⟨(coordsX x).property,h⟩

theorem finite_period_normalize (q : Target 2) : {y : YAn | period (normalize y) = q}.Finite := by
  have hi : Function.Injective (fun y : YAn => (coordsY y).val) :=
    Subtype.val_injective.comp yEquiv.injective
  refine ((finite_resolved_fibers q).preimage hi.injOn).subset fun y h => ⟨(coordsY y).property,?_⟩
  rw [← normalize_coords]
  exact h

/-- A lift germ on the analytification, with holomorphic entries on plots.
In particular, no extension of the entries to the ambient space is required. -/
def HasLift {T : Type} [TopologicalSpace T] [Plots T] (f : T → Target 2) (x : T) : Prop :=
  ∃ l : T → Domain 2, (∀ i, RegAt .hol (fun y => (l y i : ℂ)) x) ∧
    ∀ᶠ y in 𝓝 x, f y = project (l y)

/-- The horizontal lifts in the smooth chart represent the actual composite. -/
theorem resolved_horizontal (y : YAn) :
    ∃ F : ℂ × ℂ → Target 2, (∀ z : YAn, F (coordsY z).val = period (normalize z)) ∧
      HorizontalLiftAt Y F (coordsY y).val := by
  refine ⟨periodMap ∘ resolve, ?_, resolved_lift (coordsY y).property⟩
  intro z
  rw [period, normalize_coords]; rfl

theorem resolved_holomorphic (y : YAn) : HasLift (period ∘ normalize) y := by
  obtain ⟨F,hF,h⟩ := resolved_horizontal y
  obtain ⟨l,ha,he⟩ := horizontalLiftAt_iff.mp h
  refine ⟨fun z => l (coordsY z).val, fun i =>
    (holAt_of_analyticAt (ha i)).comp (f := fun z : YAn => (coordsY z).val)
      (hol_coordsY y).subtype_val, ?_⟩
  filter_upwards [(hol_coordsY y).subtype_val.continuousAt.eventually he] with z hz
  exact (hF z).symm.trans (hz (coordsY z).property)

/-- A germ of the conductor through the branch point. Its arbitrary value at
zero keeps the domain equal to `ℂ` without adding a point with `s = 0`. -/
def conductorDisc (s : ℂ) : XAn := pointX
  ⟨singular (if s = 0 then 1 else s), singular_mem (by split <;> simp_all)⟩

theorem disc_coords {s : ℂ} (hs : s ≠ 0) : (coordsX (conductorDisc s)).val = singular s := by
  unfold conductorDisc
  rw [show ∀ p, coordsX (pointX p) = p from xEquiv.apply_symm_apply]
  simp only [ite_eq_right hs]

theorem disc_holomorphic : RegAt .hol conductorDisc (1/4) := by
  let f : ℂ → X := fun s =>
    ⟨singular (if s = 0 then 1 else s), singular_mem (by split <;> simp_all)⟩
  have hf : RegAt .hol f (1/4) := by
    apply regAt_subtype.mpr
    have h : RegAt .hol singular (1/4) := regAt_id.prodMk (regAt_const.prodMk regAt_const)
    apply h.congr
    filter_upwards [continuousAt_id.eventually_ne (show (1/4 : ℂ) ≠ 0 by norm_num)] with s hs
    simp only [f, ite_eq_right (show s ≠ 0 from hs)]
  exact (hol_pointX _).comp hf

def branchPoint := conductorDisc (1/4)

theorem branch_nonnormal : ¬ IsIntegrallyClosed ((XSpec ℂ).presheaf.stalk branchPoint.val.support) := by
  rw [nonnormal_iff, branchPoint, disc_coords (by norm_num : (1/4 : ℂ) ≠ 0)]
  exact ⟨rfl,rfl⟩

/-- An intrinsic plot-holomorphic lift would pull back along the conductor to
an impossible germ lifting the moving Legendre invariant at `s = 1/4`. -/
theorem no_branch_lift : ¬ HasLift period branchPoint := by
  rintro ⟨l,ha,he⟩
  apply no_disc_lift (f := period ∘ conductorDisc) 0
  · filter_upwards [continuousAt_id.eventually_ne (show (1/4 : ℂ) ≠ 0 by norm_num)] with s hs
    rw [Function.comp_apply, period, disc_coords (show s ≠ 0 from hs)]
    exact ⟨![branchJ s,Branch.legendreJ 3],rfl,rfl⟩
  · refine ⟨l ∘ conductorDisc, fun i => ((ha i).comp disc_holomorphic).analyticAt, ?_⟩
    filter_upwards [disc_holomorphic.continuousAt.eventually he] with s hs _
    exact hs

end Period

/-- The surface part of §7 on the actual complex fibre, with its product period
quotient. The two pullback squares identify both schemes and the resolving map.
The point obstruction uses only the restriction of a putative lift to a disc. -/
theorem section_seven_surface_fibre :
    IsPullback (Sp.map (changeX complexBase)) (pX ℂ) (pX Sixth) (Sp.map complexBase) ∧
    IsPullback (Sp.map (changeY complexBase)) (π ℂ) (π Sixth) (Sp.map (changeX complexBase)) ∧
    ResolutionFacts ℂ sixComplex ∧ ringKrullDim (XRing ℂ) = 2 ∧
    (∀ y, (xHomeo (normalize y)).val = resolve (yHomeo y).val) ∧
    Continuous period ∧
    (∀ q, {x : XAn | period x = q}.Finite ∧ {y : YAn | period (normalize y) = q}.Finite) ∧
    (∀ y : YAn, HasLift (period ∘ normalize) y ∧
      ∃ F : ℂ × ℂ → Target 2, (∀ z : YAn, F (yHomeo z).val = period (normalize z)) ∧
        HorizontalLiftAt Y F (yHomeo y).val) ∧
    (xHomeo branchPoint).val = singular (1/4) ∧
    ¬ IsIntegrallyClosed ((XSpec ℂ).presheaf.stalk branchPoint.val.support) ∧
    ¬ HasLift period branchPoint :=
  ⟨baseChangeX complexBase, baseChangeπ complexBase, complex_resolution, complex_dim.1,
    normalize_coords, period_continuous, fun q => ⟨finite_period q, finite_period_normalize q⟩,
    fun y => ⟨resolved_holomorphic y, resolved_horizontal y⟩, disc_coords (by norm_num),
    branch_nonnormal, no_branch_lift⟩

end Q478.Branch.Surface.Fibre
