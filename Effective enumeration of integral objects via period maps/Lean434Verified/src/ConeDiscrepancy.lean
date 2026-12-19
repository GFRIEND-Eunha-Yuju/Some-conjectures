import Mathlib.RingTheory.DiscreteValuationRing.TFAE
import Mathlib.RingTheory.OrderOfVanishing.Basic
import ConeResolution
import Q478.ConeResolution
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.Discrepancy
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth
import OAI.NumberTheory.Transcendence.Geo.Point.Aff

/-!
# The exceptional term in the bicanonical divisor of the quotient cone (§7)

On the two actual invariant blowup charts compare the square of the volume in
`s,a,b` with the pullback of the discriminant `(1-4s)(a²+b²)(a²+2b²)`.
The exceptional ideal used here is the scheme-theoretic inverse image of the
vertex. All volumes are sections of the determinant of the cotangent sheaf.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch
open scoped nonZeroDivisors

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

variable (i : Axis)
local instance discrepancyChartRing : CommRing (Chart i) := (chart i).toCommRing
local instance discrepancyQuotientRing : CommRing (Downstairs i) := (fixed i).toCommRing
local instance discrepancyAlgebra : Algebra (Downstairs i) (Chart i) := (fixed i).toAlgebra

def exceptional : (Sp (Downstairs i)).IdealSheafData :=
  (Sp.ideal center).comap (resolutionMap i)

theorem cuts_exceptional : Cuts (exceptional i) 1 (Sp.raw (resolve i (axis i))) where
  reg x := (Sp (Downstairs i)).regAt_𝒪.mpr (Sp.regAt_raw _ x)
  stalk x := by
    change ((Sp.ideal center).comap (Sp.map (resolve i))).stalk x = _
    rw [Sp.comap_ideal, center_map, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton,
      Sp.raw_apply]

theorem exceptional_isCartier : (exceptional i).IsCartier := by
  apply (cuts_exceptional i).isCartier
  intro x
  let := ((Sp (Downstairs i)).ptOs x).toRingHom.toAlgebra
  have := Sp.isLocalization_ptOs x
  have : x.asIdeal.IsPrime := x.isPrime
  have hr : resolve i (axis i) ∈ (Downstairs i)⁰ := by
    rw [mem_nonZeroDivisors_iff_left]
    intro b hb
    apply Subtype.ext
    exact radial_cancel i (y := 0) ((congrArg Subtype.val hb).trans (mul_zero _).symm)
  exact IsLocalization.nonZeroDivisors_le_comap x.asIdeal.primeCompl ((Sp (Downstairs i)).Os x) hr

def discriminant : QuotientRing := signSquare .time * signSquare .c * signSquare .d

def other : Axis → QuotientRing
  | .a => bCoord
  | .b => aCoord

def slopeRay : Axis → Ray
  | .a => .b
  | .b => .a

private theorem slopeRay_eq :
    pullback i (other i).val = pullback i (axis i).val * direction i (slopeRay i) := by
  rw [radial_direction]
  cases i <;> rfl

section Generators
variable {D : Type} [CommRing D]

private theorem sixth_ext (f g : sixthRing →+* D) (x : sixthRing) : f x = g x := by
  obtain ⟨x,hx⟩ := x
  refine Subring.closure_induction (s := ({1 / 6} : Set ℚ))
    (p := fun z hz => f ⟨z,hz⟩ = g ⟨z,hz⟩) ?_ (by change f 0 = g 0; simp)
      (by change f 1 = g 1; simp) ?_ ?_ ?_ hx
  · intro z hz
    let a : sixthRing := ⟨z, Subring.subset_closure hz⟩
    have e : 6 * a = 1 := by
      apply Subtype.ext
      change (↑(6 : sixthRing) : ℚ) * z = 1
      rw [Set.mem_singleton_iff.mp hz]
      change (sixthRing.subtype (6 : sixthRing)) * (1 / 6) = 1
      rw [map_ofNat]
      norm_num
    have ef := congrArg f e
    have eg := congrArg g e
    simp only [map_mul, map_ofNat, map_one] at ef eg
    exact (IsUnit.of_mul_eq_one (f a) ef).mul_left_cancel (ef.trans eg.symm)
  · intro x y hx hy h k
    change f (⟨x,hx⟩ + ⟨y,hy⟩) = g (⟨x,hx⟩ + ⟨y,hy⟩)
    rw [map_add, map_add, h, k]
  · intro x hx h
    change f (-⟨x,hx⟩) = g (-⟨x,hx⟩)
    rw [map_neg, map_neg, h]
  · intro x y hx hy h k
    change f (⟨x,hx⟩ * ⟨y,hy⟩) = g (⟨x,hx⟩ * ⟨y,hy⟩)
    rw [map_mul, map_mul, h, k]

private theorem parameter_ext (f g : Laurent →+* D) (e : f parameter = g parameter) : f = g := by
  open LaurentPolynomial in
    have e' : f (T 1) = g (T 1) := e
    apply RingHom.ext
    intro z
    refine LaurentPolynomial.induction_on z (fun a => sixth_ext (f.comp C) (g.comp C) a)
      (fun h k => by rw [map_add, map_add, h, k]) ?_ ?_
    · intro n a h
      rw [T_add, ← mul_assoc, map_mul, map_mul g, h, e']
    · intro n a h
      apply ((isUnit_T (R := sixthRing) 1).map f).mul_right_cancel
      rw [← map_mul, mul_assoc, ← T_add, sub_add_cancel, e', ← map_mul, mul_assoc,
        ← T_add, sub_add_cancel, h]

private theorem coord_ext (f g : Cover parameter →+* D)
    (et : f (coord parameter .t) = g (coord parameter .t))
    (ev : ∀ j, f (component j) = g (component j)) : f = g := by
  have ht := congrArg f (coord_equations parameter).1
  have ht' := congrArg g (coord_equations parameter).1
  simp only [map_mul, map_sub, map_one, et] at ht ht'
  have hc := parameter_ext (f.comp (algebraMap Laurent (Cover parameter)))
    (g.comp (algebraMap Laurent (Cover parameter))) (ht.symm.trans ht')
  apply Ideal.Quotient.ringHom_ext
  refine MvPolynomial.ringHom_ext (fun r => DFunLike.congr_fun hc r) ?_
  intro j
  change f (coord parameter j) = g (coord parameter j)
  cases j with
  | t => exact et
  | a => exact ev .a
  | b => exact ev .b
  | c => exact ev .c
  | d => exact ev .d
  | w =>
    have ea : f (coord parameter .a) = g (coord parameter .a) := ev .a
    have eb : f (coord parameter .b) = g (coord parameter .b) := ev .b
    have ef := congrArg f (coord_equations parameter).2.2.2
    have eg := congrArg g (coord_equations parameter).2.2.2
    simp only [denom, map_mul, map_pow, map_add, map_sub, map_ofNat, map_one, ea, eb] at ef eg
    exact (IsUnit.of_mul_eq_one _ ef).mul_left_cancel (ef.trans eg.symm)

/-- The actual subalgebra in the localization is generated by t, the radius,
and the three nonconstant projective directions. -/
private theorem chart_ext (f g : Chart i →+* D)
    (et : f (pullback i (coord parameter .t)) = g (pullback i (coord parameter .t)))
    (er : f (pullback i (axis i).val) = g (pullback i (axis i).val))
    (eu : f (direction i (slopeRay i)) = g (direction i (slopeRay i)))
    (ec : f (direction i .c) = g (direction i .c))
    (ed : f (direction i .d) = g (direction i .d)) : f = g := by
  have eh (j) : f (direction i j) = g (direction i j) := by
    cases j with
    | a => cases i with
      | a => rw [direction_a, map_one, map_one]
      | b => exact eu
    | b => cases i with
      | a => exact eu
      | b => rw [direction_b, map_one, map_one]
    | c => exact ec
    | d => exact ed
  have e : f.comp (pullback i) = g.comp (pullback i) := by
    apply coord_ext _ _ et
    intro j
    rw [RingHom.comp_apply, RingHom.comp_apply, ← radial_direction, map_mul, map_mul, er, eh]
  apply RingHom.ext
  rintro ⟨z,hz⟩
  refine Algebra.adjoin_induction (s := Set.range (fraction i)) (R := Cover parameter)
    (p := fun a ha => f ⟨a,ha⟩ = g ⟨a,ha⟩) ?_ (fun r => DFunLike.congr_fun e r) ?_ ?_ hz
  · rintro _ ⟨j,rfl⟩
    exact eh j
  · intro a b ha hb h k
    change f (⟨a,ha⟩ + ⟨b,hb⟩) = g (⟨a,ha⟩ + ⟨b,hb⟩)
    rw [map_add, map_add, h, k]
  · intro a b ha hb h k
    change f (⟨a,ha⟩ * ⟨b,hb⟩) = g (⟨a,ha⟩ * ⟨b,hb⟩)
    rw [map_mul, map_mul, h, k]

end Generators

section Volumes

variable {X S : Scheme.{0}} {f : X ⟶ S}

private lemma dx_prod (x : X) (a b : X.Os x) :
    cotangent.dx f x (a*b) = a • cotangent.dx f x b + b • cotangent.dx f x a :=
  Diff.dx_mul ((cotangent.family f).diff.stalk x) _ _

private lemma dx_one (x : X) : cotangent.dx f x 1 = 0 :=
  Diff.dx_one ((cotangent.family f).diff.stalk x)

private lemma dx_nat (x : X) (n : ℕ) : cotangent.dx f x n = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, map_add, ih, dx_one, add_zero]

variable (h : SmoothN f 3) (x : X)

private def lastLinear (a b : X.Os x) : cotangent f x →ₗ[X.Os x] X.Os x :=
  (h.cot.volume x).toMultilinearMap.toLinearMap
    ![cotangent.dx f x a, cotangent.dx f x b, 0] 2

private lemma lastLinear_apply (a b c : X.Os x) :
    lastLinear h x a b (cotangent.dx f x c) = h.volume x ![a,b,c] := by
  apply congrArg (h.cot.volume x)
  funext j
  fin_cases j <;> rfl

private lemma eq_dx_vec (a b c : X.Os x) :
    cotangent.dx f x ∘ ![a,b,c] =
      ![cotangent.dx f x a, cotangent.dx f x b, cotangent.dx f x c] := by
  funext j
  fin_cases j <;> rfl

/-- The two changes of variables are `s=t(1-t)` and the non-axis coordinate `ru`. -/
private theorem volume_substitution (t r u : X.Os x) :
    h.volume x ![t*(1-t),r,r*u] = (1-2*t) * r * h.volume x ![t,r,u] := by
  have ht : cotangent.dx f x (t*(1-t)) = (1-2*t) • cotangent.dx f x t := by
    rw [dx_prod, map_sub, dx_one, zero_sub, two_mul, sub_smul, sub_smul,
      add_smul, one_smul, smul_neg]
    abel
  have hr : h.volume x ![t,r,r] = 0 :=
    (h.cot.volume x).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  have he : h.volume x ![t,r,r*u] = r * h.volume x ![t,r,u] := by
    rw [← lastLinear_apply, dx_prod, map_add, map_smul, map_smul, lastLinear_apply,
      lastLinear_apply, hr, smul_zero, add_zero, smul_eq_mul]
  rw [mul_assoc, ← he, SmoothN.volume, SmoothN.volume, eq_dx_vec, eq_dx_vec, ht]
  let v := ![cotangent.dx f x t, cotangent.dx f x r, cotangent.dx f x (r*u)]
  have e (w : cotangent f x) : ![w, cotangent.dx f x r, cotangent.dx f x (r*u)] =
      Function.update v 0 w := by funext j; fin_cases j <;> rfl
  rw [e, AlternatingMap.map_update_smul, ← e, smul_eq_mul]

/-- On a ramification locus use the signed direction `v` as the last coordinate.
`v²=m+n u²` gives `2v vol(v) = 2n u vol(u)` even at `v=0`. -/
private theorem volume_switch (t r u v : X.Os x) (m n : ℕ)
    (eq : v^2 = m + (n : X.Os x) * u^2) (two : IsUnit (2 : X.Os x))
    (hn : IsUnit (n : X.Os x)) (hu : IsUnit u) (hv : IsUnit (h.volume x ![t,r,v])) :
    Associated (h.volume x ![t,r,u]) v := by
  have e := congrArg (fun z => lastLinear h x t r (cotangent.dx f x z)) eq
  simp only [sq, dx_prod, map_add, dx_nat, map_smul, smul_zero, zero_add,
    add_zero, lastLinear_apply, smul_eq_mul] at e
  have e' : (2 * n * u) * h.volume x ![t,r,u] = v * (2 * h.volume x ![t,r,v]) := by
    linear_combination -e
  refine (associated_unit_mul_right _ _ ((two.mul hn).mul hu)).trans ?_
  rw [e']
  exact associated_mul_unit_left _ _ (two.mul hv)

private theorem unit_volume (t r u : X.Os x)
    (e : (f.mapOs x).UnramCoord ![t,r,u]) : IsUnit (h.volume x ![t,r,u]) := by
  have := h.smooth
  have k := f.smoothAt x
  exact h.volume_chart ⟨k.fpAt, e.chart k.formal k.fpAt.essFiniteType (by
    change Nat.card (Fin 3) ≤ f.rdim x
    rw [h.rdim, Nat.card_fin])⟩

end Volumes

/-- A unit root of a square has a unique infinitesimal lift once its square is fixed. -/
private lemma root_ext {A B : Type} [CommRing A] [CommRing B]
    (p : B →+* A) (hp : RingHom.ker p ^ 2 = ⊥) (a b : A →+* B)
    (ha : p.comp a = RingHom.id A) (hb : p.comp b = RingHom.id A)
    (two : IsUnit (2 : A)) {z : A} (hz : IsUnit z) (e : a (z^2) = b (z^2)) : a z = b z := by
  have hn : a z - b z ∈ RingHom.ker p := by
    rw [RingHom.mem_ker, map_sub]
    exact sub_eq_zero.mpr ((DFunLike.congr_fun ha z).trans (DFunLike.congr_fun hb z).symm)
  have hn' := Ideal.mul_mem_mul hn hn
  rw [← sq, ← sq, hp, Ideal.mem_bot] at hn'
  rw [map_pow, map_pow] at e
  apply sub_eq_zero.mp
  apply ((two.mul hz).map a).mul_left_cancel
  rw [mul_zero, map_mul, map_ofNat]
  linear_combination e + hn'

private lemma unit_sq {A : Type} [CommRing A] {v : A} (h : IsUnit (v^2)) : IsUnit v :=
  (IsUnit.mul_iff.mp (by rw [← sq]; exact h : IsUnit (v * v))).1

section Directions
variable {X S : Scheme.{0}} {f : X ⟶ S} (h : SmoothN f 3) (x : X)

private lemma coord_ne {t r v : X.Os x} (two : IsUnit (2 : X.Os x))
    (hv : IsUnit (h.volume x ![t,r,v])) : (1-2*t ≠ 0) ∧ r ≠ 0 ∧ v ≠ 0 := by
  obtain ⟨b, hb⟩ := (h.cot.isUnit_volume_iff (cotangent.dx f x ∘ ![t,r,v])).mp hv
  have hne (j : Fin 3) : cotangent.dx f x (![t,r,v] j) ≠ 0 := by
    change (cotangent.dx f x ∘ ![t,r,v]) j ≠ 0
    rw [← hb]
    exact b.ne_zero j
  refine ⟨fun e => hne 0 ?_, fun e => hne 1 ?_, fun e => hne 2 ?_⟩
  · change cotangent.dx f x t = 0
    apply two.smul_eq_zero.mp
    have he := congrArg (cotangent.dx f x) (sub_eq_zero.mp e)
    rw [dx_one, two_mul, map_add] at he
    rw [two_smul]
    exact he.symm
  · change cotangent.dx f x r = 0
    rw [e, map_zero]
  · change cotangent.dx f x v = 0
    rw [e, map_zero]

/-- The two equations of the curve determine all differentials given any one
of the three direction coordinates for which the complementary minor is a unit. -/
private theorem volume_direction (t r u c d : X.Os x) (m n : ℕ)
    (ec : c^2 = 1 + u^2) (ed : d^2 = (m : X.Os x) + n*u^2)
    (two : IsUnit (2 : X.Os x)) (hm : IsUnit (m : X.Os x)) (hn : IsUnit (n : X.Os x))
    (hcd : IsUnit c ∨ IsUnit d)
    (gen : ∀ {B : Type} [CommRing B] (a b : X.Os x →+* B),
      a.comp (f.mapOs x) = b.comp (f.mapOs x) → a t = b t → a r = b r →
        a u = b u → a c = b c → a d = b d → a = b) :
    Associated (h.volume x ![t,r,u]) (c*d) ∧ 1-2*t ≠ 0 ∧ r ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 := by
  have hchart (v : X.Os x) (he :
      ∀ {B : Type} [CommRing B] (a b : X.Os x →+* B),
        (∀ z, IsUnit z → a (z^2) = b (z^2) → a z = b z) → a v = b v →
        a u = b u ∧ a c = b c ∧ a d = b d) : IsUnit (h.volume x ![t,r,v]) := by
    apply unit_volume h
    apply RingHom.UnramCoord.of_ext
    intro B inst p hp a b ha hb ef ez
    obtain ⟨eu,ec',ed'⟩ := he a b (fun _ => root_ext p hp a b ha hb two) (ez 2)
    exact gen a b ef (ez 0) (ez 1) eu ec' ed'
  by_cases hc : IsUnit c
  · by_cases hd : IsUnit d
    · have hvol : IsUnit (h.volume x ![t,r,u]) := by
        apply hchart
        intro B inst a b sqr eu
        refine ⟨eu, sqr c hc ?_, sqr d hd ?_⟩
        · rw [ec, map_add, map_add, map_one, map_one, map_pow, map_pow, eu]
        · simp only [ed, map_add, map_mul, map_natCast, map_pow, eu]
      obtain ⟨ht, hr, -⟩ := coord_ne h x two hvol
      exact ⟨(associated_one_iff_isUnit.mpr hvol).trans
        (associated_one_iff_isUnit.mpr (hc.mul hd)).symm, ht, hr, hc.ne_zero, hd.ne_zero⟩
    · have hu : IsUnit u := by
        have e : IsUnit (d^2 + -(n*u^2)) := by rw [ed, add_neg_cancel_right]; exact hm
        rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add e with hd'|hu
        · exact (hd (unit_sq hd')).elim
        · exact unit_sq (IsUnit.mul_iff.mp ((IsUnit.neg_iff _).mp hu)).2
      have hv : IsUnit (h.volume x ![t,r,d]) := by
        apply hchart
        intro B inst a b sqr hd'
        have eu := sqr u hu (by
          apply (hn.map a).mul_left_cancel
          have e := congrArg (fun z => z^2) hd'
          rw [← map_pow, ← map_pow, ed] at e
          simp only [map_add, map_mul, map_natCast] at e ⊢
          exact add_left_cancel e)
        exact ⟨eu, sqr c hc (by simp only [ec, map_add, map_pow, map_one, eu]), hd'⟩
      obtain ⟨ht,hr,hne⟩ := coord_ne h x two hv
      exact ⟨(volume_switch h x t r u d m n ed two hn hu hv).trans
        (associated_unit_mul_right d c hc), ht, hr, hc.ne_zero, hne⟩
  · have hd := hcd.resolve_left hc
    have hu : IsUnit u := by
      have e : IsUnit (c^2 + -(u^2)) := by rw [ec, add_neg_cancel_right]; exact isUnit_one
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add e with hc'|hu
      · exact (hc (unit_sq hc')).elim
      · exact unit_sq ((IsUnit.neg_iff _).mp hu)
    have hv : IsUnit (h.volume x ![t,r,c]) := by
      apply hchart
      intro B inst a b sqr hc'
      have eu := sqr u hu (by
        have e := congrArg (fun z => z^2) hc'
        rw [← map_pow, ← map_pow, ec, map_add, map_add, map_one, map_one] at e
        exact add_left_cancel e)
      exact ⟨eu, hc', sqr d hd (by simp only [ed, map_add, map_mul, map_natCast, map_pow, eu])⟩
    obtain ⟨ht,hr,hne⟩ := coord_ne h x two hv
    exact ⟨(volume_switch h x t r u c 1 1 (by simpa using ec) two (by simp) hu hv).trans
      (associated_mul_unit_right c d hd), ht, hr, hne, hd.ne_zero⟩

end Directions

namespace ComplexCharts

open CategoryTheory.Limits ComplexFibre

private theorem chart_pb : IsPullback (chartMap i) (πY i)
    (resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing))
    (Sp.map (algebraMap sixthRing ℂ)) :=
  (IsPullback.of_hasPullback (resolutionMap i) base).paste_vert
    (Sp.pb_tensor sixthRing ℂ QuotientRing).flip

private theorem cover_pb : IsPullback (blowupMap i) (πU i)
    (projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing))
    (Sp.map (algebraMap sixthRing ℂ)) :=
  (IsPullback.of_hasPullback (projection i) (chartMap i)).paste_vert (chart_pb i)

/-- This is the pullback of the vertex ideal to the actual complex quotient chart. -/
def E : (YSpec i).IdealSheafData := (exceptional i).comap (chartMap i)

private lemma flat_complex : Flat (Sp.map (algebraMap sixthRing ℂ)) := by
  have : IsFractionRing sixthRing ℚ := by
    apply IsFractionRing.of_field
    intro z
    exact ⟨z.num, z.den, by rw [map_intCast, map_natCast, Rat.num_div_den]⟩
  have : Module.Flat sixthRing ℚ := IsLocalization.flat ℚ (sixthRing)⁰
  apply Flat.SpecMap_iff.mpr
  change (algebraMap sixthRing ℂ).Flat
  exact RingHom.flat_algebraMap_iff.mpr (Module.Flat.trans sixthRing ℚ ℂ)

theorem E_cartier : (E i).IsCartier := by
  have : Flat (chartMap i) := MorphismProperty.of_isPullback (P := @Flat) (chart_pb i).flip
    flat_complex
  exact (exceptional_isCartier i).comap (chartMap i)

private def ρ (x : USpec i) : Chart i →+* (USpec i).Os x :=
  ((blowupMap i).pt ((USpec i).ptOs x)).toRingHom

/-- The universal property of both Cartesian squares transfers the generators
of the arithmetic blowup chart to generators of the local rings over ℂ. -/
private theorem stalk_ext (x : USpec i) {B : Type} [CommRing B]
    (a b : (USpec i).Os x →+* B) (e : a.comp ((πU i).mapOs x) = b.comp ((πU i).mapOs x))
    (eg : a.comp (ρ i x) = b.comp (ρ i x)) : a = b := by
  apply Scheme.ptOs_map_injective x
  apply Scheme.pt.ext
  apply (cover_pb i).hom_ext
  · apply congrArg Scheme.pt.hom (show (blowupMap i).pt (((USpec i).ptOs x).map a) =
      (blowupMap i).pt (((USpec i).ptOs x).map b) from ?_)
    rw [Scheme.pt.pt_map, Scheme.pt.pt_map]
    apply Sp.ptEquiv.injective
    change (((blowupMap i).pt ((USpec i).ptOs x)).map a).toRingHom =
      (((blowupMap i).pt ((USpec i).ptOs x)).map b).toRingHom
    rw [Sp.toRingHom_map, Sp.toRingHom_map]
    exact eg
  · apply congrArg Scheme.pt.hom (show (πU i).pt (((USpec i).ptOs x).map a) =
      (πU i).pt (((USpec i).ptOs x).map b) from ?_)
    rw [Scheme.pt.pt_map, Scheme.pt.pt_map, Scheme.pt_ptOs, Scheme.pt.map_map,
      Scheme.pt.map_map, e]

private lemma direction_data {A : Type} [CommRing A] (g : Chart i →+* A) :
    (g (direction i .c))^2 = 1 + (g (direction i (slopeRay i)))^2 ∧
    ∃ m n : ℕ, IsUnit (m : A) ∧ IsUnit (n : A) ∧
      (g (direction i .d))^2 = (m : A) + n*(g (direction i (slopeRay i)))^2 := by
  have two : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (downstairs_two_unit i).map
      (g.comp (algebraMap (Downstairs i) (Chart i)))
  rw [← map_pow, ← map_pow g (direction i .d), (directions_sq i).1, (directions_sq i).2]
  cases i with
  | a =>
    simp only [slopeRay, direction_a, map_add, map_pow, map_one, one_pow, map_mul, map_ofNat]
    exact ⟨trivial,1,2,by simp,by simpa,by simp⟩
  | b =>
    simp only [slopeRay, direction_b, map_add, map_pow, map_one, one_pow, map_mul, map_ofNat]
    exact ⟨add_comm ..,2,1,by simpa,by simp,by simp [add_comm]⟩

private lemma direction_units {A : Type} [CommRing A] [IsLocalRing A] (g : Chart i →+* A) :
    IsUnit (g (direction i .c)) ∨ IsUnit (g (direction i .d)) := by
  have cop := (coprime_squares i).map (g.comp (algebraMap (Downstairs i) (Chart i)))
  change IsCoprime (g (direction i .c ^ 2)) (g (direction i .d ^ 2)) at cop
  rw [map_pow, map_pow] at cop
  obtain ⟨a,b,e⟩ := cop
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (e.symm ▸ isUnit_one :
    IsUnit (a * _ + b * _))).imp (fun h => unit_sq (IsUnit.mul_iff.mp h).2)
      (fun h => unit_sq (IsUnit.mul_iff.mp h).2)

private lemma up_volume (h : SmoothN (πU i) 3) (x : USpec i) :
    let g := ρ i x
    let r := g (pullback i (axis i).val)
    let t := g (pullback i (coord parameter .t))
    Associated (h.volume x ![t,r,g (direction i (slopeRay i))])
      (g (direction i .c) * g (direction i .d)) ∧ 1 - 2*t ≠ 0 ∧ r ≠ 0 ∧
      g (direction i .c) ≠ 0 ∧ g (direction i .d) ≠ 0 := by
  have two : IsUnit (2 : (USpec i).Os x) := by
    simpa only [map_ofNat] using (downstairs_two_unit i).map
      ((ρ i x).comp (algebraMap (Downstairs i) (Chart i)))
  obtain ⟨ec,m,n,hm,hn,ed⟩ := direction_data i (ρ i x)
  refine volume_direction h x _ _ _ _ _ m n ec ed two hm hn (direction_units i _) ?_
  intro B inst a b e et er eu ec' ed'
  exact stalk_ext i x a b e (chart_ext i _ _ et er eu ec' ed')

/-- The maps from the complex resolved quotient to the original invariant model. -/
def down : YSpec i ⟶ Sp QuotientRing := contraction i ≫ base

theorem down_eq : down i = chartMap i ≫ resolutionMap i :=
  (pullback.condition (f := resolutionMap i) (g := base)).symm

theorem E_eq : E i = (Sp.ideal center).comap (down i) := by
  rw [down_eq, comap_comp]
  rfl

private lemma up_coord (x : USpec i) (a : QuotientRing) :
    (forget i).mapOs x ((down i).spCoord a (forget i x)) = ρ i x (pullback i a.val) := by
  have e : forget i ≫ down i = blowupMap i ≫ Sp.map
      ((pullback i).comp (invariantRing parameter).val.toRingHom) := by
    change forget i ≫ contraction i ≫ base = _
    rw [← square i, Sp.map_comp, ← Category.assoc]
    rfl
  rw [← Scheme.Hom.rawMap_apply, ← Scheme.Hom.comp_spCoord, e, Scheme.Hom.spCoord_comp_map,
    Scheme.Hom.spCoord_apply]
  rfl

private lemma up_disc {A : Type} [CommRing A] (g : Chart i →+* A) :
    let r := g (pullback i (axis i).val)
    let t := g (pullback i (coord parameter .t))
    g (pullback i discriminant.val) =
      ((1-2*t)*r*(g (direction i .c)*g (direction i .d))*r)^2 := by
  change g (pullback i ((signSquare .time).val * (signSquare .c).val * (signSquare .d).val)) = _
  rw [← anti_sq, ← anti_sq, ← anti_sq]
  simp only [map_mul, map_pow, anti, map_sub, map_ofNat, map_one]
  change ((2 * g (pullback i (coord parameter .t)) - 1)^2 *
    g (pullback i (component .c))^2 * g (pullback i (component .d))^2) = _
  rw [← radial_direction, ← radial_direction i .d, map_mul, map_mul g _ (direction i .d)]
  ring

/-- Coordinates pulled back from the original quotient, in the order `s,a,b`
or `s,b,a`. The order makes no difference after squaring. -/
def parameters : Fin 3 → (YSpec i).Raw :=
  ![(down i).spCoord sCoord, (down i).spCoord (axis i), (down i).spCoord (other i)]

def topForm (h : SmoothN (πY i) 3) : (YSpec i).Raw :=
  fun y => h.volume y (fun j => parameters i j y)

theorem reg_topForm (h : SmoothN (πY i) 3) : (canonical (πY i)).Reg (topForm i h) := by
  intro y
  exact h.cot.regAt_volume (t := fun j z => cotangent.dx (πY i) z (parameters i j z))
    (fun j => cotangent.regAt_dx _ (by fin_cases j <;> exact (down i).regAt_spCoord _ _))

private theorem up_parameters (x : USpec i) :
    let g := ρ i x
    let r := g (pullback i (axis i).val)
    let t := g (pullback i (coord parameter .t))
    (forget i).mapOs x ∘ (fun j => parameters i j (forget i x)) =
      ![t*(1-t),r,r*g (direction i (slopeRay i))] := by
  funext j
  fin_cases j
  · change (forget i).mapOs x ((down i).spCoord sCoord (forget i x)) =
      ρ i x (pullback i (coord parameter .t)) * (1-ρ i x (pullback i (coord parameter .t)))
    rw [up_coord, show sCoord.val = coord parameter .t * (1 - coord parameter .t) from
      (coord_equations parameter).1.symm, map_mul, map_sub, map_one, map_mul, map_sub, map_one]
  · exact up_coord i x (axis i)
  · change (forget i).mapOs x ((down i).spCoord (other i) (forget i x)) =
      ρ i x (pullback i (axis i).val) * ρ i x (direction i (slopeRay i))
    rw [up_coord, slopeRay_eq, map_mul]

private theorem up_comparison (h : SmoothN (πY i) 3) (x : USpec i) :
    let p := (forget i).mapOs x
    let y := forget i x
    Associated (p ((topForm i h y * (down i).spCoord (axis i) y)^2))
      (p ((down i).spCoord discriminant y)) := by
  have : Etale (forget i) := (forget_finite_etale i).2.1
  let k : SmoothN (πU i) 3 := h.precomp (forget i)
  have he := h.volume_etale k (p := forget i) rfl ((forget i).etaleAt x)
    (fun j => parameters i j (forget i x))
  rw [up_parameters, volume_substitution] at he
  dsimp only
  rw [map_pow, map_mul, up_coord, up_coord, up_disc]
  apply Associated.pow_pow
  apply Associated.mul_right
  exact he.trans (Associated.mul_left _ (up_volume i k x).1)

/-- Scheme-theoretic pullback of the principal discriminant divisor. -/
def Delta : (YSpec i).IdealSheafData :=
  (Sp.ideal (Ideal.span {discriminant})).comap (down i)

private lemma cuts_down (a : QuotientRing) :
    Cuts ((Sp.ideal (Ideal.span {a})).comap (down i)) 1 ((down i).spCoord a) where
  reg y := (YSpec i).regAt_𝒪.mpr ((down i).regAt_spCoord _ _)
  stalk y := by
    rw [stalk_comap, Sp.stalk_ideal, Ideal.map_span, Set.image_singleton,
      Ideal.map_span, Set.image_singleton, Scheme.Hom.spCoord_def, Scheme.Hom.rawMap_apply,
      Sp.raw_apply]

private lemma cuts_axis : Cuts (E i) 1 ((down i).spCoord (axis i)) := by
  have h := (cuts_exceptional i).comap (chartMap i)
  rw [map_one] at h
  rw [down_eq]
  change Cuts _ 1 ((chartMap i ≫ Sp.map (resolve i)).spCoord _)
  rw [Scheme.Hom.spCoord_comp_map]
  exact h

private theorem span_comparison (h : SmoothN (πY i) 3) (y : YSpec i) :
    (Delta i).stalk y = Ideal.span {((topForm i h y) * (down i).spCoord (axis i) y)^2} := by
  have : Etale (forget i) := (forget_finite_etale i).2.1
  obtain ⟨x,rfl⟩ := (forget_finite_etale i).2.2.1 y
  rw [show (Delta i).stalk _ = _ from (cuts_down i discriminant).stalk (forget i x)]
  have he := up_comparison i h x
  exact le_antisymm (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_of_mapOs_dvd (forget i) x he.dvd)) (Ideal.span_singleton_le_span_singleton.mpr
    (dvd_of_mapOs_dvd (forget i) x he.symm.dvd))

/-- On both complex quotient charts, `div((ds ∧ da ∧ db)²) + 2E = π*div(Δ)`.
The right-hand side includes the branch-time and both ramification loci of the
projection to `s,a,b`. The comparison is on the entire chart. -/
theorem bicanonical_cuts (h : SmoothN (πY i) 3) :
    Cuts (Delta i) ((canonical (πY i) * cartierLine (E i))^2)
      ((topForm i h * cartierSection (E i))^2) where
  reg := ((reg_topForm i h).mul (cuts_cartier (E_cartier i)).reg).pow 2
  stalk y := by
    obtain ⟨u, -, e⟩ := (cuts_axis i).exists_iso (cuts_cartier (E_cartier i)) (E_cartier i)
    rw [span_comparison i h, ← e, Pi.pow_apply, Pi.mul_apply, Pi.mul_apply, ← mul_assoc,
      mul_pow _ (u.val y), Ideal.span_singleton_mul_right_unit ((Pi.isUnit_iff.mp u.isUnit y).pow 2) _]

/-- The discriminant is regular in the non-zero-divisor sense, even at points
lying over the branch time or either ramification locus. -/
theorem Delta_cartier (h : SmoothN (πY i) 3) : (Delta i).IsCartier := by
  have : Etale (forget i) := (forget_finite_etale i).2.1
  let k : SmoothN (πU i) 3 := h.precomp (forget i)
  have := h.smooth
  have := k.smooth
  apply (cuts_down i discriminant).isCartier
  intro y
  obtain ⟨x,rfl⟩ := (forget_finite_etale i).2.2.1 y
  have := ((πU i).smoothAt x).isDomain
  have := ((πY i).smoothAt (forget i x)).isDomain
  apply mem_nonZeroDivisors_of_ne_zero
  intro hz
  have e := congrArg ((forget i).mapOs x) hz
  rw [up_coord, up_disc, map_zero] at e
  obtain ⟨-, ht, hr, hc, hd⟩ := up_volume i k x
  exact (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hr)
    (mul_ne_zero hc hd)) hr)) e

/-- The quotient of the square of the volume by the discriminant is a frame
of `2(K_Y+E)`. The equality specifying the frame is written without division
so that it holds in the local rings over all the zeros of the discriminant. -/
theorem log_bicanonical_frame (h : SmoothN (πY i) 3) :
    ∃ w : (YSpec i).Rawˣ, ((canonical (πY i) * cartierLine (E i))^2).Reg w.val ∧
      (down i).spCoord discriminant * w.val = (topForm i h * cartierSection (E i))^2 := by
  simpa only [div_one] using (cuts_down i discriminant).exists_iso (bicanonical_cuts i h)
    (Delta_cartier i h)

theorem log_bicanonical_trivial (h : SmoothN (πY i) 3) :
    ((canonical (πY i) * cartierLine (E i))^2).Isomorphic 1 :=
  (bicanonical_cuts i h).isomorphic (cuts_down i discriminant) (Delta_cartier i h)

/-! ## Divisorial lower bound on arbitrary smooth threefolds mapping to the quotient -/
namespace Divisorial

open IsDiscreteValuationRing

private lemma deriv_factor {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (F : R → R) (leib : ∀ a b, F (a*b) = a * F b + b * F a)
    {p d : R} (hp : Irreducible p) (hd : d ∣ F p) (hu : ∀ u, d ∣ p * F u) (a : R) :
    d * a ∣ p * F a := by
  by_cases h : a = 0
  · subst a
    have e := leib 0 0
    simp at e
    simp [e]
  obtain ⟨n,u,rfl⟩ := eq_unit_mul_pow_irreducible h hp
  clear h
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (associated_mul_unit_left _ _ u.isUnit).dvd.trans (hu _)
  | succ n ih =>
    rw [pow_succ, ← mul_assoc (↑u : R) (p^n) p, leib, mul_add]
    obtain ⟨k,hk⟩ := hd
    obtain ⟨l,hl⟩ := ih
    refine ⟨k+l,?_⟩
    rw [hk]
    linear_combination p * hl

section
variable {Z : Scheme.{0}} {g : Z ⟶ Sp ℂ} (h : SmoothN g 3) (z : Z)

include h in
private lemma stalk_dvr [IsDomain (Z.Os z)] (hz : Order.coheight z = 1) : IsDiscreteValuationRing (Z.Os z) := by
  have := h.smooth
  have := (g.smoothAt z).isRegularLocalRing
  have := (g.smoothAt z).isDomain
  apply IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp
  rw [Scheme.coheight_of_regular] at hz
  exact_mod_cast hz

private abbrev V (a b c : Z.Os z) := h.volume z ![a,b,c]

private lemma prod3 (a b c d : Z.Os z) :
    V h z a b (c*d) = c * V h z a b d + d * V h z a b c := by
  unfold V
  rw [← lastLinear_apply, dx_prod, map_add, map_smul, map_smul, lastLinear_apply,
    lastLinear_apply, smul_eq_mul, smul_eq_mul]

private lemma swap13 (a b c : Z.Os z) : V h z c b a = - V h z a b c := by
  have e : ![c,b,a] = ![a,b,c] ∘ Equiv.swap (0 : Fin 3) 2 := by
    funext j; fin_cases j <;> rfl
  unfold V
  rw [e]
  exact (h.cot.volume z).map_swap (cotangent.dx g z ∘ ![a,b,c]) (i := 0) (j := 2) (by decide)

private lemma swap23 (a b c : Z.Os z) : V h z a c b = - V h z a b c := by
  have e : ![a,c,b] = ![a,b,c] ∘ Equiv.swap (1 : Fin 3) 2 := by
    funext j; fin_cases j <;> rfl
  unfold V
  rw [e]
  exact (h.cot.volume z).map_swap (cotangent.dx g z ∘ ![a,b,c]) (i := 1) (j := 2) (by decide)

private lemma prod2 (a b c d : Z.Os z) :
    V h z a (b*c) d = b * V h z a c d + c * V h z a b d := by
  rw [swap23, prod3, swap23 h z a c d, swap23 h z a b d]; ring

private lemma prod1 (a b c d : Z.Os z) :
    V h z (a*b) c d = a * V h z b c d + b * V h z a c d := by
  rw [swap13, prod3, swap13 h z b c d, swap13 h z a c d]; ring

private lemma repeat13 (a b : Z.Os z) : V h z a b a = 0 :=
  (h.cot.volume z).map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)

private lemma repeat23 (a b : Z.Os z) : V h z a b b = 0 :=
  (h.cot.volume z).map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)

private lemma repeat12 (a b : Z.Os z) : V h z a a b = 0 :=
  (h.cot.volume z).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private lemma pole [IsDomain (Z.Os z)] [IsDiscreteValuationRing (Z.Os z)]
    {p : Z.Os z} (hp : Irreducible p) (a b c : Z.Os z) :
    a*b*c ∣ p * V h z a b c := by
  have one (u t : Z.Os z) : t ∣ V h z p t u := by
    apply (mul_dvd_mul_iff_left hp.ne_zero).mp
    exact deriv_factor (fun w ↦ V h z p w u) (fun x y ↦ prod2 h z p x y u) hp
      (by rw [repeat12]; exact dvd_zero _) (fun w ↦ dvd_mul_right p _) t
  have pair (t u : Z.Os z) : t*u ∣ V h z p t u := by
    apply (mul_dvd_mul_iff_left hp.ne_zero).mp
    rw [← mul_assoc p t u]
    exact deriv_factor (V h z p t) (prod3 h z p t) hp
      (by rw [repeat13]; exact dvd_zero _) (fun w ↦ mul_dvd_mul_left _ (one w t)) u
  have two (u t c : Z.Os z) : u*t ∣ p * V h z u t c := by
    rw [mul_comm u t]
    apply deriv_factor (fun w ↦ V h z w t c) (fun x y ↦ prod1 h z x y t c) hp
    · exact one c t
    · intro w
      rw [show V h z w t c = - V h z c t w from swap13 h z c t w, mul_neg, dvd_neg]
      conv_lhs => rw [← one_mul t]
      apply deriv_factor (fun v ↦ V h z c v w) (fun x y ↦ prod2 h z c x y w) hp
      · exact one_dvd _
      · exact fun _ ↦ one_dvd _
  rw [mul_assoc, mul_comm a]
  apply deriv_factor (fun w ↦ V h z w b c) (fun x y ↦ prod1 h z x y b c) hp
  · exact pair b c
  · intro w
    rw [swap13, mul_neg, dvd_neg, mul_comm b c]
    exact two c b w

private lemma sum3 (a b c d : Z.Os z) :
    V h z a b (c+d) = V h z a b c + V h z a b d := by
  unfold V
  rw [← lastLinear_apply, map_add, map_add, lastLinear_apply, lastLinear_apply]

private lemma sum2 (a b c d : Z.Os z) :
    V h z a (b+c) d = V h z a b d + V h z a c d := by
  rw [swap23, sum3, swap23 h z a b d, swap23 h z a c d]; ring

private lemma branch (s a b : Z.Os z) :
    V h z (1-4*s) a b = -(4 * V h z s a b) := by
  rw [swap13, swap13 h z b a s]
  unfold V
  have four : cotangent.dx g z 4 = 0 := by simpa using dx_nat (f := g) z 4
  rw [← lastLinear_apply, map_sub, dx_one, dx_prod, four, smul_zero, add_zero, zero_sub,
    map_neg, map_smul, smul_eq_mul, lastLinear_apply]; ring

private lemma quadrics (s a b : Z.Os z) :
    V h z s (a^2+b^2) (a^2+2*b^2) = 4 * (a*b) * V h z s a b := by
  rw [two_mul, sq, sq]
  simp only [sum2, sum3, prod2, prod3, repeat23, show V h z s b a = - V h z s a b from
    swap23 h z s a b]
  ring

/-- Multiply the two logarithmic volume bounds. The Jacobian of the two cone
quadrics contributes exactly the two factors that cancel on the left. -/
private theorem square_dvd [IsDomain (Z.Os z)] [IsDiscreteValuationRing (Z.Os z)]
    {p : Z.Os z} (hp : Irreducible p) (four : IsUnit (4 : Z.Os z)) (s a b : Z.Os z) :
    (1-4*s) * ((1-4*s) * (a^2+b^2) * (a^2+2*b^2)) ∣ p^2 * V h z s a b ^ 2 := by
  by_cases hab : a*b = 0
  · rcases mul_eq_zero.mp hab with ha|hb
    · subst a
      have e : V h z s 0 b = 0 := by
        rw [swap23, V, ← lastLinear_apply, map_zero, map_zero, neg_zero]
      simp [e]
    · subst b
      have e : V h z s a 0 = 0 := by rw [V, ← lastLinear_apply, map_zero, map_zero]
      simp [e]
  have e := pole h z hp (1-4*s) a b
  have f := pole h z hp (1-4*s) (a^2+b^2) (a^2+2*b^2)
  rw [branch, mul_neg, dvd_neg] at e
  rw [branch, quadrics, mul_neg, dvd_neg] at f
  apply (mul_dvd_mul_iff_left hab).mp
  apply (four.pow 3).dvd_mul_left.mp
  convert mul_dvd_mul e f using 1 <;> ring

end

variable {Z : Scheme.{0}} (q : Z ⟶ Sp D) (h : SmoothN (q ≫ πX) 3) (z : Z)

/-- The ordered numerator before squaring, definitionally the volume used by `Glue`. -/
def jac : Z.Raw := fun y ↦ h.volume y (fun j ↦
  ![(q ≫ base).spCoord sCoord, (q ≫ base).spCoord aCoord, (q ≫ base).spCoord bCoord] j y)

/-- The actual discriminant of the invariant projection, without division. -/
abbrev delta : Z.Raw := (q ≫ base).spCoord discriminant

/-- The equation of the ramified time, including its multiplicity. -/
abbrev timeFactor : Z.Raw := (q ≫ base).spCoord (signSquare .time)

/-- No factorization through a resolution or normal crossings hypothesis is required.
At a prime of any smooth threefold over the quotient, the time factor times the
full discriminant divides the square of the volume times a uniformizer squared. -/
theorem cone_pole_dvd (hz : Order.coheight z = 1) {p : Z.Os z} (hp : Irreducible p) :
    timeFactor q z * delta q z ∣ p^2 * jac q h z ^ 2 := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  let e : QuotientRing →+* Z.Os z := (Pi.evalRingHom _ z).comp (q ≫ base).spCoord
  have four : IsUnit (4 : Z.Os z) := by
    have two : IsUnit (2 : Z.Os z) := by simpa only [map_ofNat] using quotient_two_unit.map e
    convert two.mul two using 1
    norm_num
  have hj : jac q h z = V h z (e sCoord) (e aCoord) (e bCoord) := by
    apply congrArg (h.volume z)
    funext j
    fin_cases j <;> rfl
  rw [hj]
  change e (signSquare .time) * e discriminant ∣ _
  simp only [discriminant, signSquare, map_mul, map_sub, map_one, map_ofNat, map_add, map_pow]
  exact square_dvd h z hp four _ _ _

/-- The squared residue has at most a double pole. This inequality in `ℕ∞` also
covers maps with identically vanishing Jacobian or discriminant on a component. -/
theorem cone_order_bound (hz : Order.coheight z = 1) :
    Ring.ord (Z.Os z) (delta q z) ≤ 2 + Ring.ord (Z.Os z) (jac q h z ^ 2) ∧
    Ring.ord (Z.Os z) (timeFactor q z * delta q z) ≤
      2 + Ring.ord (Z.Os z) (jac q h z ^ 2) := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  obtain ⟨p,hp⟩ := exists_irreducible (Z.Os z)
  have he := Ring.ord_le_ord_of_dvd (cone_pole_dvd q h z hz hp)
  have hn := mem_nonZeroDivisors_of_ne_zero hp.ne_zero
  rw [Ring.ord_mul' _ (pow_mem hn 2), Ring.ord_pow hn, Ring.ord_of_irreducible hp,
    two_smul, one_add_one_eq_two] at he
  exact ⟨(Ring.ord_le_ord_mul _ _).trans he, he⟩

/-- Normalization is the same as in the index calculation: first subtract the two
orders in the rationals, then divide by two and add one. -/
def logDiscrepancy : ℚ := 1 +
  ((Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat -
    ((Ring.ord (Z.Os z) (delta q z)).toNat : ℚ)) / 2

/-- The time contribution survives the cancellation. Only generic nonvanishing of
this volume at the stalk is needed to make all three orders finite. -/
theorem cone_log_discrepancy (hz : Order.coheight z = 1) (hj : jac q h z ≠ 0) :
    Ring.ord (Z.Os z) (jac q h z ^ 2) < ⊤ ∧
    Ring.ord (Z.Os z) (delta q z) < ⊤ ∧
    Ring.ord (Z.Os z) (timeFactor q z) < ⊤ ∧
    ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) / 2 ≤ logDiscrepancy q h z ∧
    0 ≤ logDiscrepancy q h z := by
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  obtain ⟨p,hp⟩ := exists_irreducible (Z.Os z)
  have hdvd := cone_pole_dvd q h z hz hp
  have hn := ne_zero_of_dvd_ne_zero (mul_ne_zero (pow_ne_zero 2 hp.ne_zero)
    (pow_ne_zero 2 hj)) hdvd
  have hd := right_ne_zero_of_mul hn
  have ht := left_ne_zero_of_mul hn
  have hv := Ring.ord_lt_top (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 hj))
  have hdv := Ring.ord_lt_top (mem_nonZeroDivisors_of_ne_zero hd)
  have htv := Ring.ord_lt_top (mem_nonZeroDivisors_of_ne_zero ht)
  have he := (cone_order_bound q h z hz).2
  rw [Ring.ord_mul _ (mem_nonZeroDivisors_of_ne_zero hd)] at he
  have htwo : (2 : ℕ∞) < ⊤ := by exact ENat.natCast_lt_top 2
  have heq := ENat.toNat_le_toNat he (ENat.add_lt_top.mpr ⟨htwo, hv⟩).ne
  rw [ENat.toNat_add htv.ne hdv.ne, ENat.toNat_add htwo.ne hv.ne, ENat.toNat_ofNat] at heq
  have hq : ((Ring.ord (Z.Os z) (timeFactor q z)).toNat : ℚ) +
      (Ring.ord (Z.Os z) (delta q z)).toNat ≤
      2 + (Ring.ord (Z.Os z) (jac q h z ^ 2)).toNat := by exact_mod_cast heq
  refine ⟨hv, hdv, htv, ?_, ?_⟩
  · unfold logDiscrepancy
    linarith
  · unfold logDiscrepancy
    linarith [Nat.cast_nonneg (α := ℚ) (Ring.ord (Z.Os z) (timeFactor q z)).toNat]

/-- In particular, a divisor centered at the branch time cannot compute zero
log discrepancy for this normalized square. -/
theorem branch_log_discrepancy (hz : Order.coheight z = 1) (hj : jac q h z ≠ 0)
    (ht : ¬ IsUnit (timeFactor q z)) : 1 / 2 ≤ logDiscrepancy q h z := by
  obtain ⟨_,_,hf,he,_⟩ := cone_log_discrepancy q h z hz hj
  have := h.smooth
  have := ((q ≫ πX).smoothAt z).isDomain
  have := stalk_dvr h z hz
  obtain ⟨p,hp⟩ := exists_irreducible (Z.Os z)
  have hm : timeFactor q z ∈ IsLocalRing.maximalIdeal (Z.Os z) := ht
  rw [(irreducible_iff_uniformizer _).mp hp, Ideal.mem_span_singleton] at hm
  have hi := Ring.ord_le_ord_of_dvd hm
  rw [Ring.ord_of_irreducible hp] at hi
  have hn := ENat.toNat_le_toNat hi hf.ne
  rw [ENat.toNat_one] at hn
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hn) (by norm_num)) he

/-- On the explicit quotient charts generic nonvanishing follows from the already
proved equality of Cartier divisors, including above the exceptional locus. -/
theorem chart_jac_ne (i : Axis) (k : SmoothN (πY i) 3) (y : YSpec i) :
    jac (contraction i) k y ≠ 0 := by
  have hj : topForm i k y ≠ 0 := by
    have hv := (bicanonical_cuts i k).regular (Delta_cartier i k) y
    rw [Pi.pow_apply, Pi.mul_apply] at hv
    intro he
    rw [he, zero_mul, zero_pow (by decide : 2 ≠ 0)] at hv
    exact nonZeroDivisors.ne_zero hv rfl
  cases i with
  | a => exact hj
  | b =>
    have e : (fun j ↦ parameters .b j y) =
        ![(down .b).spCoord sCoord y, (down .b).spCoord bCoord y, (down .b).spCoord aCoord y] := by
      funext j; fin_cases j <;> rfl
    have ej : jac (contraction .b) k y = V k y ((down .b).spCoord sCoord y)
        ((down .b).spCoord aCoord y) ((down .b).spCoord bCoord y) := by
      apply congrArg (k.volume y)
      funext j; fin_cases j <;> rfl
    unfold topForm at hj
    rw [e] at hj
    rw [ej, swap23]
    exact neg_ne_zero.mpr hj

/-- Both charts, with no assumption on the orders, multiplicity or smoothness
of the exceptional divisor and no assumption on a section of the double cover. -/
theorem chart_log_discrepancy (i : Axis) (k : SmoothN (πY i) 3) (y : YSpec i)
    (hy : Order.coheight y = 1) :
    0 ≤ logDiscrepancy (contraction i) k y ∧
    (¬ IsUnit (timeFactor (contraction i) y) → 1 / 2 ≤ logDiscrepancy (contraction i) k y) := by
  have hj := chart_jac_ne i k y
  exact ⟨(cone_log_discrepancy _ k y hy hj).2.2.2.2, branch_log_discrepancy _ k y hy hj⟩

private lemma chart_sq (i : Axis) (k : SmoothN (πY i) 3) (y : YSpec i) :
    topForm i k y ^ 2 = jac (contraction i) k y ^ 2 := by
  cases i with
  | a => rfl
  | b =>
    have e : (fun j ↦ parameters .b j y) = (fun j ↦
        ![(down .b).spCoord sCoord, (down .b).spCoord aCoord,
          (down .b).spCoord bCoord] j y) ∘ Equiv.swap (1 : Fin 3) 2 := by
      funext j; fin_cases j <;> rfl
    have hv : topForm .b k y = -jac (contraction .b) k y := by
      unfold topForm
      rw [e]
      exact (k.cot.volume y).map_swap (cotangent.dx (πY .b) y ∘ (fun j ↦
        ![(down .b).spCoord sCoord, (down .b).spCoord aCoord,
          (down .b).spCoord bCoord] j y)) (i := 1) (j := 2) (by decide)
    rw [hv, neg_sq]

/-- The pole bound forces multiplicity one without assuming reducedness of E. -/
theorem chart_exceptional (i : Axis) (k : SmoothN (πY i) 3) (y : YSpec i)
    (hy : Order.coheight y = 1) (he : y ∈ (E i).support) :
    (E i).colength y = 1 ∧ logDiscrepancy (contraction i) k y = 0 ∧
    IsUnit (timeFactor (contraction i) y) := by
  have := k.smooth
  have := (πY i).smoothAt y |>.isDomain
  have := LocallyOfFiniteType.isLocallyNoetherian (πY i)
  have hf := (E_cartier i).colength_lt_top hy
  have hj := chart_jac_ne i k y
  have hv := (cone_log_discrepancy _ k y hy hj).1
  obtain ⟨w,_,hw⟩ := log_bicanonical_frame i k
  have eq : delta (contraction i) y * w.val y =
      jac (contraction i) k y ^ 2 * cartierSection (E i) y ^ 2 := by
    rw [← chart_sq, ← mul_pow]
    exact congrFun hw y
  have hc := (cuts_cartier (E_cartier i)).regular (E_cartier i) y
  have ec : Ring.ord ((YSpec i).Os y) (cartierSection (E i) y) = (E i).colength y := by
    rw [colength, (cuts_cartier (E_cartier i)).stalk]; rfl
  have ee : logDiscrepancy (contraction i) k y = 1 - ((E i).colength y).toNat := by
    unfold logDiscrepancy
    rw [← Ring.ord_mul_of_isUnit_right (Pi.isUnit_iff.mp w.isUnit y) (delta (contraction i) y),
      eq, Ring.ord_mul _ (pow_mem hc 2), Ring.ord_pow hc, ec, two_smul,
      ENat.toNat_add hv.ne (ENat.add_lt_top.mpr ⟨hf,hf⟩).ne, ENat.toNat_add hf.ne hf.ne,
      Nat.cast_add, Nat.cast_add]
    ring
  have hn : (E i).colength y ≠ 0 := fun e ↦ colength_eq_zero.mp e he
  have hp : 1 ≤ ((E i).colength y).toNat := Nat.one_le_iff_ne_zero.mpr
    (fun e ↦ (ENat.toNat_eq_zero.mp e).elim hn hf.ne)
  have hq : (1 : ℚ) ≤ ((E i).colength y).toNat := by exact_mod_cast hp
  obtain ⟨hb,ht⟩ := chart_log_discrepancy i k y hy
  have hz : logDiscrepancy (contraction i) k y = 0 := by linarith
  refine ⟨(ENat.toNat_eq_iff one_ne_zero).mp ?_,hz,?_⟩
  · have h1 : (((E i).colength y).toNat : ℚ) = 1 := by linarith
    exact_mod_cast h1
  · by_contra hnu
    linarith [ht hnu]

end Divisorial
end ComplexCharts
end Q478.Cone.QuotientModel.Resolution
end
