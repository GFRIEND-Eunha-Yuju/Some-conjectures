import TheoremSeven
import Mathlib.Algebra.QuadraticAlgebra.Basic

noncomputable section
namespace Q478.Cone.QuotientModel.Arithmetic
open Q478.Branch
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 4800

/-! Normality of the arithmetic cone. We eliminate the Laurent parameter first,
then adjoin the two square roots over a polynomial ring and invert the open
conditions. All arguments take place before base change to the complex numbers. -/

section Quadratic
open QuadraticAlgebra
variable {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]

omit [IsDomain R] [IsIntegrallyClosed R] in
private lemma normal_of_embedding {B K : Type} [CommRing B] [Field K]
    [Algebra R B] [Module.Finite R B] [Algebra R K] (f : B →ₐ[R] K)
    (hf : Function.Injective f) (h : ∀ x : K, IsIntegral R x → ∃ y, f y = x) :
    IsDomain B ∧ IsIntegrallyClosed B := by
  have : IsDomain B := Function.Injective.isDomain f hf
  refine ⟨inferInstance, (isIntegrallyClosed_iff (FractionRing B)).mpr ?_⟩
  intro x hx
  let := f.toRingHom.toAlgebra
  have : IsScalarTower R B K := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let j : FractionRing B →ₐ[B] K := IsFractionRing.liftAlgHom
    (g := Algebra.ofId B K) (show Function.Injective (Algebra.ofId B K) from hf)
  have := Algebra.IsIntegral.of_finite R B
  obtain ⟨y,hy⟩ := h (j x) (isIntegral_trans _ (hx.map j))
  exact ⟨y, j.injective ((j.commutes y).trans hy)⟩

private lemma nonsquare {p : R} (hn : p ≠ 0) (hu : ¬ IsUnit p)
    (hr : ∀ x : R, p ∣ x ^ 2 → p ∣ x) :
    ∀ z : FractionRing R, z ^ 2 ≠ algebraMap R _ p + 0 * z := by
  intro z hz
  rw [zero_mul,add_zero] at hz
  obtain ⟨r,rfl⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (by decide : 0 < 2) (x := z) (by rw [hz]; exact isIntegral_algebraMap)
  rw [← map_pow] at hz
  have he := IsFractionRing.injective R (FractionRing R) hz
  obtain ⟨s,hs⟩ := hr r (dvd_of_eq he.symm)
  apply hu
  apply IsUnit.of_mul_eq_one (s^2)
  apply mul_left_cancel₀ hn
  rw [mul_one, ← mul_assoc, ← sq, ← mul_pow, ← hs, he]

private lemma integral_coordinates {p : R} (h2 : IsUnit (2:R)) (hn : p ≠ 0)
    (hr : ∀ x : R, p ∣ x ^ 2 → p ∣ x)
    (z : QuadraticAlgebra (FractionRing R) (algebraMap R _ p) 0) (hz : IsIntegral R z) :
    ∃ x y : R, algebraMap R (FractionRing R) x = z.re ∧ algebraMap R (FractionRing R) y = z.im := by
  let F := FractionRing R
  let i := algebraMap R F
  let K := QuadraticAlgebra F (i p) 0
  let conj : K →ₐ[R] K := { starRingEnd K with
    commutes' := by
      intro r
      change star (⟨i r,0⟩ : K) = ⟨i r,0⟩
      simp }
  have hc : IsIntegral R (star z) := hz.map conj
  have ht : IsIntegral R (2 * z.re) := by
    apply IsIntegral.tower_bot (B := K) QuadraticAlgebra.algebraMap_injective
    have he : trace z = 2 * z.re := by simp [trace_def]
    rw [← he, algebraMap_trace_eq_add_star]
    exact hz.add hc
  have hnorm : IsIntegral R (QuadraticAlgebra.norm z) := by
    apply IsIntegral.tower_bot (B := K) QuadraticAlgebra.algebraMap_injective
    rw [algebraMap_norm_eq_mul_star]
    exact hz.mul hc
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp h2
  have hre : IsIntegral R z.re := by
    have e : i v * (2 * z.re) = z.re := by
      rw [← mul_assoc, mul_comm (i v), ← map_ofNat i 2, ← map_mul,hv,map_one,one_mul]
    rw [← e]
    exact (isIntegral_algebraMap (x := v)).mul ht
  have him : IsIntegral R (i p * z.im ^ 2) := by
    have e : i p * z.im ^ 2 = z.re * z.re - QuadraticAlgebra.norm z := by
      rw [norm_def]; dsimp only [i,F]; ring
    rw [e]
    exact (hre.mul hre).sub hnorm
  obtain ⟨u,hu⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral him
  obtain ⟨w,hw⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := R) (x := i p * z.im) (by decide : 0 < 2) (by
      rw [mul_pow,sq (i p),mul_assoc]; exact (isIntegral_algebraMap (x := p)).mul him)
  have he : w ^ 2 = p * u := by
    apply IsFractionRing.injective R F
    rw [map_pow,hw,map_mul,hu,mul_pow,sq (i p),mul_assoc]
  obtain ⟨y,hy⟩ := hr w ⟨u,he⟩
  obtain ⟨x,hx⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hre
  refine ⟨x,y,hx,?_⟩
  rw [hy,map_mul] at hw
  exact mul_left_cancel₀ ((map_ne_zero_iff i (IsFractionRing.injective R F)).mpr hn) hw

/-- A quadratic algebra over a normal domain is a normal domain when 2 is a
unit and its radicand is a nonzero nonunit generating a radical ideal. -/
theorem normal_quadratic {p : R} (h2 : IsUnit (2:R)) (hn : p ≠ 0) (hu : ¬ IsUnit p)
    (hr : ∀ x : R, p ∣ x ^ 2 → p ∣ x) :
    IsDomain (QuadraticAlgebra R p 0) ∧ IsIntegrallyClosed (QuadraticAlgebra R p 0) := by
  let F := FractionRing R
  let i := algebraMap R F
  let K := QuadraticAlgebra F (i p) 0
  let f : QuadraticAlgebra R p 0 →ₐ[R] K :=
    { toFun := fun z => ⟨i z.re, i z.im⟩
      map_one' := by ext <;> simp
      map_zero' := by ext <;> simp
      map_mul' := by intros; ext <;> simp [K]
      map_add' := by intros; ext <;> simp [K]
      commutes' := by intro r; change (⟨i r, i 0⟩ : K) = ⟨i r,0⟩; rw [map_zero] }
  have : Fact (∀ z : F, z^2 ≠ i p + 0*z) := ⟨nonsquare hn hu hr⟩
  apply normal_of_embedding f
  · intro x y h
    exact QuadraticAlgebra.ext (IsFractionRing.injective R F (congrArg re h))
      (IsFractionRing.injective R F (congrArg im h))
  · intro z hz
    obtain ⟨x,y,hx,hy⟩ := integral_coordinates h2 hn hr z hz
    exact ⟨⟨x,y⟩, QuadraticAlgebra.ext hx hy⟩
end Quadratic

section Branches
open Polynomial
variable {R : Type} [CommRing R]

private lemma reduce_quad (e : R) (f : R[X]) :
    ∃ u v : R, ∃ g : R[X], f = C u + C v * X + (X^2 + C e)*g := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨a,0,0,by simp⟩
  | add f g hf hg =>
    obtain ⟨u,v,r,hr⟩ := hf
    obtain ⟨x,y,s,hs⟩ := hg
    refine ⟨u+x,v+y,r+s,?_⟩
    rw [hr,hs,map_add,map_add]; ring
  | monomial n a h =>
    obtain ⟨u,v,r,hr⟩ := h
    refine ⟨-e*v,u,C v+r*X,?_⟩
    rw [pow_succ,← mul_assoc,hr,map_mul,map_neg]; ring

variable [IsDomain R]

/-- The monic pencil is reduced even over the arithmetic coefficient ring.
No factorisation over an algebraically closed field is needed. -/
private lemma radical_pencil (h2 : IsUnit (2:R)) {e : R} (he : e ≠ 0)
    (f : R[X]) (hf : X^2 + C e ∣ f^2) : X^2 + C e ∣ f := by
  let B := QuadraticAlgebra R (-e) 0
  let z : B := QuadraticAlgebra.omega
  let g := aeval z (R := R)
  have hzero : g (X^2 + C e) = 0 := by
    simp only [g,map_add,map_pow,aeval_X,aeval_C]
    rw [sq]
    rw [show z*z = algebraMap R B (-e) from QuadraticAlgebra.omega_mul_omega_eq_mk]
    rw [map_neg,neg_add_cancel]
  have hs := map_dvd g hf
  rw [hzero,zero_dvd_iff,map_pow] at hs
  obtain ⟨u,v,r,hr⟩ := reduce_quad e f
  have hv : g f = ⟨u,v⟩ := by
    rw [hr,map_add,map_mul,hzero,zero_mul,add_zero]
    simp only [g,map_add,map_mul,aeval_C,aeval_X]
    ext <;> simp [z,B]
  rw [hv,sq] at hs
  have hreal : u*u + -e*v*v = 0 := congrArg QuadraticAlgebra.re hs
  have him : u*v + v*u + 0*v*v = 0 := congrArg QuadraticAlgebra.im hs
  have huv : u*v = 0 := by
    apply (mul_eq_zero.mp (show 2*(u*v) = 0 by linear_combination him)).resolve_left h2.ne_zero
  have huv' : u = 0 ∧ v = 0 := by
    rcases mul_eq_zero.mp huv with hu | hv'
    · simp [hu,he] at hreal
      exact ⟨hu,hreal⟩
    · simp [hv'] at hreal
      exact ⟨hreal,hv'⟩
  exact ⟨r, by simpa [huv'.1,huv'.2] using hr⟩

private lemma cancel_X {q y : R[X]} (hq : ¬ X ∣ q) (h : q ∣ X * y) : q ∣ y := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := (prime_X.dvd_mul.mp (show X ∣ q*r by rw [← hr]; exact dvd_mul_right _ _)).resolve_left hq
  exact ⟨s,mul_left_cancel₀ X_ne_zero (by rw [hr,hs]; ring)⟩

private lemma cancel_pencil {e : R} (h : 2*e ≠ 0) (y : R[X])
    (hy : X^2 + C (2*e) ∣ (X^2 + C e)*y) : X^2 + C (2*e) ∣ y := by
  have hq : ¬ X ∣ (X^2 + C (2*e) : R[X]) := by
    rw [X_dvd_iff]; simpa using h
  apply cancel_X hq
  apply cancel_X hq
  have hs := dvd_sub (dvd_mul_of_dvd_right hy (2 : R[X]))
    (dvd_mul_right (X^2 + C (2*e)) y)
  convert hs using 1
  rw [map_mul,map_ofNat]; ring

omit [IsDomain R] in
/-- The second branch stays reduced on the first double cover. The common
vertex does not introduce a repeated component. -/
private lemma radical_upstairs {p q : R} (h2 : IsUnit (2:R))
    (hr : ∀ x : R, q ∣ x^2 → q ∣ x) (hc : ∀ y : R, q ∣ p*y → q ∣ y)
    (z : QuadraticAlgebra R p 0) (hz : algebraMap R _ q ∣ z^2) : algebraMap R _ q ∣ z := by
  rw [sq,QuadraticAlgebra.algebraMap_dvd_iff,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] at hz
  have hxy : q ∣ z.re*z.im := by
    apply h2.dvd_mul_left.mp
    convert hz.2 using 1; ring
  have hx : q ∣ z.re := by
    apply hr
    apply hr
    have hs := dvd_sub (dvd_mul_of_dvd_right hz.1 (z.re^2))
      (dvd_mul_of_dvd_right hxy (p*z.im*z.re))
    convert hs using 1; ring
  rw [QuadraticAlgebra.algebraMap_dvd_iff]
  refine ⟨hx,hr _ (hc _ ?_)⟩
  have hs := dvd_sub hz.1 (dvd_mul_of_dvd_left hx z.re)
  convert hs using 1; ring
end Branches

section Descent
variable {S T : Type} [CommRing S] [CommRing T] [IsDomain T] [IsIntegrallyClosed T]

/-- Descent along a split inclusion by clearing a denominator in the smaller ring. -/
private lemma normal_retract (i : S →+* T) (r : T →+* S) (h : r.comp i = RingHom.id _) :
    IsDomain S ∧ IsIntegrallyClosed S := by
  have e (s : S) : r (i s) = s := DFunLike.congr_fun h s
  have hi : Function.Injective i := Function.LeftInverse.injective (show Function.LeftInverse r i from e)
  have : IsDomain S := Function.Injective.isDomain i hi
  refine ⟨inferInstance,(isIntegrallyClosed_iff (FractionRing S)).mpr ?_⟩
  intro x hx
  let j := algebraMap T (FractionRing T)
  let g : FractionRing S →+* FractionRing T := IsFractionRing.lift
    (g := j.comp i) ((IsFractionRing.injective T _).comp hi)
  have eg (s : S) : g (algebraMap S (FractionRing S) s) = j (i s) :=
    IsFractionRing.lift_algebraMap _ _
  have hg : IsIntegral T (g x) := by
    have eq : g.comp (algebraMap S (FractionRing S)) = j.comp i := RingHom.ext eg
    have hv := RingHom.IsIntegralElem.map hx g
    rw [eq] at hv
    exact RingHom.IsIntegralElem.of_comp hv
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hg
  obtain ⟨⟨a,b⟩,hb⟩ := IsLocalization.surj (nonZeroDivisors S) x
  have hh : y * i b.val = i a := by
    apply IsFractionRing.injective T (FractionRing T)
    have he := congrArg g hb
    simp only [map_mul,eg] at he
    rw [map_mul,hy]; exact he
  have he := congrArg r hh
  rw [map_mul,e,e] at he
  refine ⟨r y,mul_right_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective S (FractionRing S))).mpr
    (nonZeroDivisors.ne_zero b.property)) ?_⟩
  rw [← map_mul,he]; exact hb.symm
end Descent

section Tower
open Polynomial
variable {R S : Type} [CommRing R] [CommRing S]

private lemma root_lift (f : R →+* S) (p : R) (c : S) (hc : c^2 = f p) :
    ∃ g : QuadraticAlgebra R p 0 →+* S, (∀ a, g (algebraMap R _ a) = f a) ∧
      g QuadraticAlgebra.omega = c := by
  let := f.toAlgebra
  have hc' : c*c = p • (1:S) + (0:R) • c := by
    rw [← sq,hc,zero_smul,add_zero,Algebra.smul_def,mul_one]; rfl
  let g : QuadraticAlgebra R p 0 →ₐ[R] S := QuadraticAlgebra.lift ⟨c,hc'⟩
  exact ⟨g.toRingHom,g.commutes,by change (0:R) • (1:S) + (1:R) • c = c; simp⟩

variable [IsDomain R] [IsIntegrallyClosed R]

/-- Build both double covers, together with the specialization of the roots.
Here `e` will be the square of the second plane coordinate. -/
private lemma double_plane (h2 : IsUnit (2:R)) (e : R) (he : e ≠ 0)
    (f : R[X] →+* S) (c d : S) (hc : c^2 = f (X^2 + C e)) (hd : d^2 = f (X^2 + C (2*e))) :
    ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsIntegrallyClosed W)
      (i : R[X] →+* W) (r : W →+* S) (u v : W), (∀ x, r (i x) = f x) ∧
        r u = c ∧ r v = d ∧ u^2 = i (X^2 + C e) ∧ v^2 = i (X^2 + C (2*e)) := by
  let p : R[X] := X^2 + C e
  let q : R[X] := X^2 + C (2*e)
  let B := QuadraticAlgebra R[X] p 0
  let j := algebraMap R[X] B
  have h2' : IsUnit (2:R[X]) := by simpa only [map_ofNat] using h2.map (C : R →+* R[X])
  have nu (a : R) : ¬ IsUnit (X^2 + C a) := by
    intro h
    have hv := natDegree_eq_zero_of_isUnit h
    rw [natDegree_X_pow_add_C] at hv
    contradiction
  obtain ⟨hB,hBN⟩ := normal_quadratic (p := p) h2' (monic_X_pow_add_C e (by decide : 2 ≠ 0)).ne_zero
    (nu e) (radical_pencil h2 he)
  have hnq : j q ≠ 0 := (map_ne_zero_iff j QuadraticAlgebra.algebraMap_injective).mpr
    (monic_X_pow_add_C _ (by decide : 2 ≠ 0)).ne_zero
  have huq : ¬ IsUnit (j q) := by
    intro h
    have hv := QuadraticAlgebra.isUnit_iff_norm_isUnit.mp h
    change IsUnit (QuadraticAlgebra.norm (algebraMap R[X] B q)) at hv
    rw [QuadraticAlgebra.norm_algebraMap,sq] at hv
    exact nu _ (isUnit_of_mul_isUnit_left hv)
  have h2B : IsUnit (2:B) := by simpa only [map_ofNat] using h2'.map j
  have h2e := mul_ne_zero h2.ne_zero he
  obtain ⟨hW,hWN⟩ := normal_quadratic h2B hnq huq
    (radical_upstairs h2' (radical_pencil h2 h2e) (cancel_pencil h2e))
  let W := QuadraticAlgebra B (j q) 0
  let k := algebraMap B W
  obtain ⟨g,eg,ec⟩ := root_lift f p c hc
  obtain ⟨r,er,ed⟩ := root_lift g (j q) d (hd.trans (eg q).symm)
  refine ⟨W,inferInstance,hW,hWN,k.comp j,r,k QuadraticAlgebra.omega,QuadraticAlgebra.omega,
    fun x => (er _).trans (eg x),(er _).trans ec,ed,?_,?_⟩
  · rw [← map_pow,sq,QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl
  · rw [sq,QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl
end Tower

section Presentation
variable {A : Type} [CommRing A]
local notation "L" => LaurentPolynomial A
local notation "s₀" => fibreParameter A
local notation "Y" => Cover (fibreParameter A)

/-- Once the Laurent parameter and the inverse have been eliminated, a
specialization from a normal domain splits after one localization. -/
private lemma localize_presentation [Nontrivial Y]
    {W : Type} [CommRing W] [IsDomain W] [IsIntegrallyClosed W]
    (σ : A →+* W) (r : W →+* Y) (t a b c d : W)
    (es : ∀ x, r (σ x) = algebraMap L Y (LaurentPolynomial.C x))
    (et : r t = coord s₀ .t) (ea : r a = coord s₀ .a) (eb : r b = coord s₀ .b)
    (ec : r c = coord s₀ .c) (ed : r d = coord s₀ .d)
    (hc : c^2 = a^2 + b^2) (hd : d^2 = a^2 + 2*b^2) :
    IsDomain Y ∧ IsIntegrallyClosed Y := by
  let z := t*(1-t)*denom a b
  have ht : r (t*(1-t)) = algebraMap L Y s₀ := by
    rw [map_mul,map_sub,map_one,et]; exact (coord_equations s₀).1
  have hw : r (denom a b) * coord s₀ .w = 1 := by
    simp only [denom,map_mul,map_add,map_pow,map_ofNat,map_sub,map_one,ea,eb]
    exact (coord_equations s₀).2.2.2
  have hz : IsUnit (r z) := by
    dsimp only [z]
    rw [map_mul,ht]
    exact ((LaurentPolynomial.isUnit_T (R := A) 1).map (algebraMap L Y)).mul
      (IsUnit.of_mul_eq_one _ hw)
  have hn : z ≠ 0 := fun h => hz.ne_zero (by rw [h,map_zero])
  let S := Localization.Away z
  let l := algebraMap W S
  have hnz := powers_le_nonZeroDivisors_of_noZeroDivisors hn
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hnz
  have : IsIntegrallyClosed S := isIntegrallyClosed_of_isLocalization _ _ hnz
  let g : S →+* Y := IsLocalization.Away.lift z hz
  have eg (x : W) : g (l x) = r x := IsLocalization.Away.lift_eq _ _ _
  have hu : IsUnit (l (t*(1-t)) * l (denom a b)) := by
    rw [← map_mul]; exact IsLocalization.Away.algebraMap_isUnit z
  have hs := isUnit_of_mul_isUnit_left hu
  have hd' := isUnit_of_mul_isUnit_right hu
  let f := LaurentPolynomial.eval₂ (l.comp σ) hs.unit
  have ef : f s₀ = l (t*(1-t)) := by
    change LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T 1) = _
    rw [LaurentPolynomial.eval₂_T,zpow_one]; rfl
  have hgf : g.comp f = algebraMap L Y := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial A))
    apply Polynomial.ringHom_ext
    · intro x
      simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C,f,LaurentPolynomial.eval₂_C,eg,es]
    · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_X]
      exact (congrArg g ef).trans ((eg _).trans ht)
  let w : S := ↑hd'.unit⁻¹
  have ew : denom (l a) (l b) * w = 1 := by
    simpa only [w,denom,map_mul,map_add,map_pow,map_ofNat,map_sub,map_one] using hd'.mul_val_inv
  let x : Coord → S
    | .t => l t
    | .a => l a
    | .b => l b
    | .c => l c
    | .d => l d
    | .w => w
  have ex : equations (f s₀) x := by
    refine ⟨?_,?_,?_,ew⟩
    · rw [ef,map_mul,map_sub,map_one]
    · simpa only [x,map_pow,map_add] using congrArg l hc
    · simpa only [x,map_pow,map_add,map_mul,map_ofNat] using congrArg l hd
  let i := BaseChange.eval s₀ f x ex
  apply normal_retract i g
  apply BaseChange.hom_ext s₀
  · intro y
    rw [RingHom.comp_apply,RingHom.id_apply,show i _ = f y from BaseChange.eval_scalar s₀ f x ex y]
    exact DFunLike.congr_fun hgf y
  intro k
  rw [RingHom.comp_apply,RingHom.id_apply,show i _ = x k from BaseChange.eval_coord s₀ f x ex k]
  cases k with
  | t => exact (eg _).trans et
  | a => exact (eg _).trans ea
  | b => exact (eg _).trans eb
  | c => exact (eg _).trans ec
  | d => exact (eg _).trans ed
  | w =>
    have e : r (denom a b) * g w = 1 := by
      rw [← eg,← map_mul,show l (denom a b) * w = 1 from hd'.mul_val_inv,map_one]
    rw [mul_comm] at e
    exact left_inv_eq_right_inv e hw
end Presentation

section Application
open Polynomial
open scoped TensorProduct
variable (A : Type) [CommRing A] [Algebra sixthRing A] [IsDomain A] [IsIntegrallyClosed A]
local notation "L" => LaurentPolynomial A
local notation "s₀" => fibreParameter A
local notation "Y" => Cover (fibreParameter A)

/-- The actual open cover over any normal domain over Z[1/6] is a normal domain.
The three polynomial variables (inside out) are t, b, a. -/
theorem cover_base_normal : IsDomain Y ∧ IsIntegrallyClosed Y := by
  let α := (algebraMap L Y).comp (LaurentPolynomial.C : A →+* L)
  let f := eval₂RingHom (eval₂RingHom (eval₂RingHom α (coord s₀ .t)) (coord s₀ .b)) (coord s₀ .a)
  have ht : f (C (C X)) = coord s₀ .t := by simp [f]
  have hb : f (C X) = coord s₀ .b := by simp [f]
  have ha : f X = coord s₀ .a := by simp [f]
  have hs (x : A) : f (C (C (C x))) = α x := by simp [f]
  have h2 : IsUnit (2:A[X][X]) := by
    simpa only [map_ofNat] using two_unit.map
      ((C : A[X] →+* A[X][X]).comp ((C : A →+* A[X]).comp (algebraMap sixthRing A)))
  have hc : (coord s₀ .c)^2 = f (X^2 + C (X^2)) := by
    rw [map_add,map_pow,map_pow,map_pow,ha,hb]; exact (coord_equations s₀).2.1
  have hd : (coord s₀ .d)^2 = f (X^2 + C (2*X^2)) := by
    rw [map_add,map_pow,map_mul,map_ofNat,map_mul,map_ofNat,map_pow,map_pow,ha,hb]
    exact (coord_equations s₀).2.2.1
  obtain ⟨W,instW,hW,hWN,i,r,c,d,er,ec,ed,uc,ud⟩ := double_plane h2 (X^2)
    (pow_ne_zero _ X_ne_zero) f (coord s₀ .c) (coord s₀ .d) hc hd
  have hD : IsUnit (denom (0 : L) 0) := by
    obtain ⟨h₃,h₂,h₄,h₃'⟩ := vertex_constants
    have hv : IsUnit (denom (0 : sixthRing) 0) := by
      simpa [denom] using (((h₃.mul h₂).mul h₄).mul h₃')
    simpa only [denom,map_mul,map_add,map_pow,map_zero,map_sub,map_ofNat,map_one]
      using hv.map (LaurentPolynomial.C.comp (algebraMap sixthRing A))
  have : Nontrivial Y := (toVertex s₀ hD).toRingHom.domain_nontrivial
  refine localize_presentation (i.comp (C.comp (C.comp C))) r (i (C (C X))) (i X)
    (i (C X)) c d (fun x => (er _).trans (hs x)) ((er _).trans ht) ((er _).trans ha)
    ((er _).trans hb) ec ed ?_ ?_
  · simpa only [map_add,map_pow] using uc
  · simpa only [map_add,map_pow,map_mul,map_ofNat] using ud

/-- Normality and integrality of the quotient after scalar extension, including
all field-valued base changes over the sixth ring. -/
theorem quotient_base_normal :
    IsDomain (A ⊗[sixthRing] QuotientRing) ∧ IsIntegrallyClosed (A ⊗[sixthRing] QuotientRing) := by
  obtain ⟨hD,hN⟩ := cover_base_normal A
  exact ⟨Function.Injective.isDomain (quotientFibreEquiv A) (quotientFibreEquiv A).injective,
    quotient_fibre_normal A⟩
end Application

/-- Both arithmetic hypotheses of `theorem_7_1_of_normal_cover`, without assumptions. -/
theorem cover_normal : IsDomain (Cover parameter) ∧ IsIntegrallyClosed (Cover parameter) := by
  have := sixth_away
  have : IsIntegrallyClosed sixthRing := isIntegrallyClosed_of_isLocalization _ _
    (powers_le_nonZeroDivisors_of_noZeroDivisors (by norm_num : (6 : ℤ) ≠ 0))
  exact cover_base_normal sixthRing

end Q478.Cone.QuotientModel.Arithmetic

namespace Q478.TheoremSeven
open Q478.Cone.QuotientModel

/-- Theorem 7.1 with the normal arithmetic invariant domain conclusion. -/
theorem theorem_7_1_arithmetic :
    Examples ∧ IsDomain QuotientRing ∧ IsIntegrallyClosed QuotientRing := by
  obtain ⟨hD,hN⟩ := Arithmetic.cover_normal
  exact theorem_7_1_of_normal_cover

#print axioms Q478.Cone.QuotientModel.Arithmetic.cover_normal
#print axioms Q478.Cone.QuotientModel.Arithmetic.quotient_base_normal
#print axioms theorem_7_1_arithmetic
end Q478.TheoremSeven
