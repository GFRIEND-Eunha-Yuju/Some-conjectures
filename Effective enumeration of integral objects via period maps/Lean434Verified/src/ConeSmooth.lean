import ConeDiscrepancy
import Q478.ConeNormal
import Mathlib.RingTheory.LocalRing.Length

/-!
# Smoothness of the two invariant resolution charts in §7

We work with the subalgebras inside the actual localizations. A polynomial
radius, followed by specialization, realizes infinitesimal points including
those on the exceptional divisor. The two direction equations yield three
étale parameters everywhere. We descend regularity through the sign cover
by comparing lengths modulo the squares of the maximal ideals.
-/

noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Q478.Branch
open scoped nonZeroDivisors

set_option synthInstance.maxSize 4800
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000

section Descent
open IsLocalRing

private theorem residue_length (R : Type) [CommRing R] [IsLocalRing R] :
    Module.length R (R ⧸ maximalIdeal R) = 1 := by
  rw [Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def]
  exact maximalIdeal.isMaximal R

private theorem length_mod_square (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    Module.length R (R ⧸ (maximalIdeal R)^2) = embeddingDim R + 1 := by
  let I := maximalIdeal R
  have h : I^2 ≤ I := Ideal.pow_le_self two_ne_zero
  have e : Function.Exact I.cotangentToQuotientSquare (Submodule.factor h) := by
    intro z
    obtain ⟨r,rfl⟩ := (I^2).mkQ_surjective z
    rw [Submodule.factor_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro hr
      exact ⟨I.toCotangent ⟨r,hr⟩,rfl⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,rfl⟩ := I.toCotangent_surjective a
      rw [Ideal.toCotangent_to_quotient_square, Submodule.mkQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.eq] at ha
      exact sub_sub_cancel b.val r ▸ I.sub_mem b.property (h ha)
  have hlen : Module.length R (CotangentSpace R) = embeddingDim R := by
    rw [Module.length_eq_of_surjective (R := ResidueField R) residue_surjective,
      Module.length_eq_finrank]
    rfl
  exact (Module.length_eq_add_of_exact _ _ I.cotangentToQuotientSquare_injective
    (Submodule.factor_surjective h) e).trans (congrArg₂ (· + ·) hlen (residue_length R))

private theorem regular_down {R S : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing S] [IsRegularLocalRing S] (f : R →+* S) [IsLocalHom f]
    (hflat : f.Flat) (hft : f.EssFiniteType) (he : f.FormallyUnramified) :
    IsRegularLocalRing R := by
  let := f.toAlgebra
  have thisLocal : IsLocalHom (algebraMap R S) := ‹IsLocalHom f›
  have : Algebra.EssFiniteType R S := hft
  have : Algebra.FormallyUnramified R S := he
  have : Module.Flat R S := hflat
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have hlen := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (A := R) S
    ((maximalIdeal R)^2)).toLinearEquiv.length_eq
  rw [length_baseChange, Ideal.map_pow, hm, residue_length, mul_one,
    length_mod_square, length_mod_square] at hlen
  have hedge : embeddingDim S = embeddingDim R := by
    exact Nat.succ.inj (by exact_mod_cast hlen)
  have : (maximalIdeal S).LiesOver (maximalIdeal R) :=
    ⟨Eq.symm (((local_hom_TFAE (algebraMap R S)).out 1 5).mp thisLocal)⟩
  have ht := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal S)
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero,
    (regular_iff S).mp inferInstance, hedge] at ht
  exact (regular_iff R).mpr ht.symm

/-- Étale descent of smoothness and its constant relative dimension over ℂ. -/
private theorem smooth_down {X Y : Scheme.{0}} (p : X ⟶ Y) (f : Y ⟶ Sp ℂ)
    [Etale p] [Surjective p] [LocallyOfFiniteType f] {n : ℕ} (h : SmoothN (p ≫ f) n) :
    SmoothN f n := by
  have hf : Smooth f := by
    apply Scheme.Hom.smooth_iff_forall_smoothAt.mpr
    intro y
    obtain ⟨x,rfl⟩ := p.surjective y
    have := LocallyOfFiniteType.isLocallyNoetherian f
    have : IsNoetherianRing (Y.Os (p x)) :=
      inferInstanceAs (IsNoetherianRing (Y.presheaf.stalk (p x)))
    have := h.smooth
    have := Scheme.Hom.smoothAt_iff_regular.mp ((p ≫ f).smoothAt x)
    exact Scheme.Hom.smoothAt_iff_regular.mpr (regular_down (p.mapOs x)
      (Flat.stalkMap p x) (p.fpAt x).essFiniteType (p.etaleAt x).formal.formallyUnramified)
  refine ⟨hf, fun y => ?_⟩
  obtain ⟨x,rfl⟩ := p.surjective y
  simpa only [p.rdim_comp f, p.rdim_of_etale, zero_add] using h.rdim x

end Descent

variable (i : Axis)
local instance chartComm : CommRing (Chart i) := (chart i).toCommRing
local instance downstairsComm : CommRing (Downstairs i) := (fixed i).toCommRing
local instance inclusionAlg : Algebra (Downstairs i) (Chart i) := (fixed i).toAlgebra

private def downScalars : sixthRing →+* Downstairs i :=
  (resolve i).comp (algebraMap sixthRing QuotientRing)

private def upScalars : sixthRing →+* Chart i :=
  (algebraMap (Downstairs i) (Chart i)).comp (downScalars i)

private lemma base_ext {A : Type} [CommRing A] (f g : sixthRing →+* A) : f = g := by
  have := sixth_away
  apply IsLocalization.ringHom_ext (Submonoid.powers (6 : ℤ))
  exact Subsingleton.elim _ _

private theorem finite_chart : (upScalars i).FinitePresentation ∧
    (downScalars i).FinitePresentation := by
  have : IsNoetherianRing sixthRing := is_noetherian_subring_closure _ (Set.finite_singleton _)
  let := (upScalars i).toAlgebra
  let := (downScalars i).toAlgebra
  have : IsScalarTower sixthRing (Cover parameter) (Chart i) :=
    IsScalarTower.of_algebraMap_eq' (R := sixthRing) (S := Cover parameter) (A := Chart i) (base_ext _ _)
  have : IsScalarTower sixthRing (Downstairs i) (Chart i) :=
    IsScalarTower.of_algebraMap_eq' (R := sixthRing) (S := Downstairs i) (A := Chart i) (base_ext _ _)
  have hft : Algebra.FiniteType sixthRing (Cover parameter) :=
    Algebra.FiniteType.trans (inferInstanceAs (Algebra.FiniteType sixthRing Laurent))
      (cover_finiteType parameter)
  have hgen : Algebra.FiniteType (Cover parameter) (Chart i) := by
    apply ((chart i).fg_iff_finiteType).mp
    have : Finite Ray := Set.finite_univ_iff.mp (by
      refine (Set.toFinite ({.a, .b, .c, .d} : Set Ray)).subset ?_
      intro j _
      cases j <;> simp)
    exact Subalgebra.fg_def.mpr ⟨_, Set.finite_range (fraction i),rfl⟩
  have hu := Algebra.FiniteType.trans hft hgen
  have hd : Algebra.FiniteType sixthRing (Downstairs i) :=
    ⟨fg_of_fg_of_fg sixthRing (Downstairs i) (Chart i) hu.1 (chart_finite i).1
      Subtype.val_injective⟩
  exact ⟨Algebra.FinitePresentation.of_finiteType.mp hu,
    Algebra.FinitePresentation.of_finiteType.mp hd⟩

private def time : Chart i := pullback i (coord parameter .t)
private def radius : Chart i := pullback i (axis i).val

section Evaluation
variable {A : Type} [CommRing A]

/-- The fraction construction only needs a regular radius, even for targets
with nilpotents. -/
private theorem ratios_regular (f : Cover parameter →+* A) (hf : f (axis i).val ∈ A⁰)
    (v : Ray → A) (hv : ∀ j, f (component j) = f (axis i).val * v j) :
    ∃ g : Chart i →+* A, (∀ r, g (pullback i r) = f r) ∧ ∀ j, g (direction i j) = v j := by
  let K := Localization.Away (f (axis i).val)
  let e := algebraMap A K
  have hi : Function.Injective e := IsLocalization.injective K (Submonoid.powers_le.mpr hf)
  have hn : IsUnit (e (f (axis i).val)) := IsLocalization.Away.algebraMap_isUnit _
  let l : Ambient i →+* K := IsLocalization.Away.lift (axis i).val (g := e.comp f) hn
  let m := l.comp (chart i).val.toRingHom
  have hl (r : Cover parameter) : l (algebraMap _ (Ambient i) r) = e (f r) :=
    IsLocalization.Away.lift_eq (axis i).val (g := e.comp f) _ r
  have hm (r : Cover parameter) : m (pullback i r) = e (f r) := hl r
  have hj (j : Ray) : m (direction i j) = e (v j) := by
    apply hn.mul_left_cancel
    rw [← hm, ← map_mul, radial_direction, hm, hm, hv, map_mul]
  have hr (x : Chart i) : m x ∈ e.range := by
    obtain ⟨x,hx⟩ := x
    change l x ∈ e.range
    change x ∈ Algebra.adjoin (Cover parameter) (Set.range (fraction i)) at hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      obtain ⟨j,rfl⟩ := h
      exact ⟨v j,(hj j).symm⟩
    | algebraMap x => exact ⟨f x,(hl x).symm⟩
    | add _ _ _ _ ha hb => rw [map_add]; exact e.range.add_mem ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact e.range.mul_mem ha hb
  choose g hg using (show ∀ x, ∃ a, e a = m x from hr)
  refine ⟨{ toFun := g
            map_zero' := hi (by rw [hg, map_zero, map_zero])
            map_one' := hi (by rw [hg, map_one, map_one])
            map_add' := fun x y => hi (by rw [hg, map_add, map_add, hg, hg])
            map_mul' := fun x y => hi (by rw [hg, map_mul, map_mul, hg, hg]) }, ?_, ?_⟩
  · exact fun r => hi ((hg _).trans (hm r))
  · exact fun j => hi ((hg _).trans (hj j))

private def mainRay : Axis → Ray
  | .a => .a
  | .b => .b

private theorem main_direction : direction i (mainRay i) = 1 := by
  cases i
  · exact direction_a
  · exact direction_b

private theorem main_component : component (mainRay i) = (axis i).val := by cases i <;> rfl

/-- Evaluation in the blowup subring over any test ring. The auxiliary
polynomial variable is regular even before specializing to a nilpotent radius. -/
private theorem evaluate (u : sixthRing →+* A) (t r : A) (v : Ray → A)
    (ht : IsUnit (t * (1-t))) (hm : v (mainRay i) = 1)
    (hc : v .c ^ 2 = v .a ^ 2 + v .b ^ 2) (hd : v .d ^ 2 = v .a ^ 2 + 2*v .b ^ 2)
    (hw : IsUnit (denom (r * v .a) (r * v .b))) :
    ∃ g : Chart i →+* A, g (time i) = t ∧ g (radius i) = r ∧ ∀ j, g (direction i j) = v j := by
  let P := Polynomial A
  let X : P := Polynomial.X
  let C : A →+* P := Polynomial.C
  let w := denom (X * C (v .a)) (X * C (v .b))
  let S := Localization.Away w
  let l := algebraMap P S
  let k := l.comp C
  let x := l X
  have hx : x ∈ S⁰ := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers w) S
    (Polynomial.monic_X.mem_nonZeroDivisors (R := A))
  have hw' : IsUnit (denom (x * k (v .a)) (x * k (v .b))) := by
    have e : IsUnit (l w) := IsLocalization.Away.algebraMap_isUnit _
    simpa only [w,denom,x,k,RingHom.comp_apply,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat]
      using e
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp hw'
  let s := k.comp (LaurentPolynomial.eval₂ u ht.unit)
  let q : Coord → S
    | .t => k t
    | .a => x * k (v .a)
    | .b => x * k (v .b)
    | .c => x * k (v .c)
    | .d => x * k (v .d)
    | .w => z
  have he : equations (s parameter) q := by
    refine ⟨?_,?_,?_,hz⟩
    · simp only [s,parameter,q,RingHom.comp_apply,LaurentPolynomial.eval₂_T,zpow_one,
        IsUnit.unit_spec,map_mul,map_sub,map_one]
    · dsimp only [q]
      rw [mul_pow, ← map_pow k, hc, map_add, map_pow, map_pow, mul_add, mul_pow, mul_pow]
    · dsimp only [q]
      rw [mul_pow, ← map_pow k, hd, map_add, map_mul k, map_ofNat, map_pow, map_pow, mul_pow, mul_pow]
      ring
  let f := BaseChange.eval parameter s q he
  have hf (j) : f (component j) = x * k (v j) := by
    cases j <;> exact BaseChange.eval_coord _ _ _ _ _
  have ha : f (axis i).val = x := by rw [← main_component, hf, hm, map_one, mul_one]
  obtain ⟨g,hg,hv⟩ := ratios_regular i f (ha.symm ▸ hx) (k ∘ v) (fun j => by rw [ha,hf]; rfl)
  let ev : P →+* A := Polynomial.evalRingHom r
  have eC (a) : ev (C a) = a := Polynomial.eval_C
  have eX : ev X = r := Polynomial.eval_X
  have eu : IsUnit (ev w) := by
    simpa only [w,denom,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,eC,eX] using hw
  let E : S →+* A := IsLocalization.Away.lift w (g := ev) eu
  have el (a) : E (l a) = ev a := IsLocalization.Away.lift_eq _ _ _
  have ek (a) : E (k a) = a := (el _).trans (eC _)
  refine ⟨E.comp g,?_,?_,fun j => by rw [RingHom.comp_apply,hv]; exact ek _⟩
  · rw [time,RingHom.comp_apply,hg]
    exact (congrArg E (BaseChange.eval_coord parameter s q he .t)).trans (ek t)
  · rw [radius,RingHom.comp_apply,hg,ha]
    exact (el _).trans eX

private theorem chart_hom_ext (f g : Chart i →+* A) (et : f (time i) = g (time i))
    (er : f (radius i) = g (radius i)) (ev : ∀ j, f (direction i j) = g (direction i j)) :
    f = g := by
  let F := f.comp (pullback i)
  let G := g.comp (pullback i)
  have eq (j) : F (component j) = G (component j) := by
    change f (pullback i (component j)) = g (pullback i (component j))
    rw [← radial_direction, map_mul, map_mul, ev]
    exact congrArg (· * g (direction i j)) er
  have e : F = G := by
    apply BaseChange.hom_ext parameter
    · let a := F.comp (algebraMap Laurent (Cover parameter))
      let b := G.comp (algebraMap Laurent (Cover parameter))
      have h : F (coord parameter .t) = G (coord parameter .t) := et
      have es : a (LaurentPolynomial.T 1) = b (LaurentPolynomial.T 1) := by
        change F (algebraMap Laurent _ parameter) = G (algebraMap Laurent _ parameter)
        rw [← (coord_equations parameter).1, map_mul, map_sub, map_one, h,
          map_mul, map_sub, map_one]
      open LaurentPolynomial in
        intro z
        change a z = b z
        refine LaurentPolynomial.induction_on z
          (fun r => RingHom.congr_fun (base_ext (a.comp C) (b.comp C)) r)
          (fun h k => by rw [map_add, map_add, h, k]) ?_ ?_
        · intro n y hy
          rw [T_add, ← mul_assoc, map_mul, map_mul b, hy, es]
        · intro n y hy
          apply ((isUnit_T (R := sixthRing) 1).map a).mul_right_cancel
          rw [← map_mul, mul_assoc, ← T_add, sub_add_cancel, es, ← map_mul, mul_assoc,
            ← T_add, sub_add_cancel, hy]
    · intro j
      cases j with
      | t => exact et
      | a => exact eq .a
      | b => exact eq .b
      | c => exact eq .c
      | d => exact eq .d
      | w =>
        have ea : F (coord parameter .a) = G (coord parameter .a) := eq .a
        have eb : F (coord parameter .b) = G (coord parameter .b) := eq .b
        have ef := congrArg F (coord_equations parameter).2.2.2
        have eg := congrArg G (coord_equations parameter).2.2.2
        simp only [denom,map_mul,map_pow,map_add,map_sub,map_ofNat,map_one,ea,eb] at ef eg
        exact (IsUnit.of_mul_eq_one _ ef).mul_left_cancel (ef.trans eg.symm)
  apply RingHom.ext
  rintro ⟨z,hz⟩
  refine Algebra.adjoin_induction (s := Set.range (fraction i)) (R := Cover parameter)
    (p := fun a ha => f ⟨a,ha⟩ = g ⟨a,ha⟩) ?_ (fun r => RingHom.congr_fun e r) ?_ ?_ hz
  · rintro _ ⟨j,rfl⟩
    exact ev j
  · intro a b ha hb h k
    change f (⟨a,ha⟩ + ⟨b,hb⟩) = g (⟨a,ha⟩ + ⟨b,hb⟩)
    rw [map_add,map_add,h,k]
  · intro a b ha hb h k
    change f (⟨a,ha⟩ * ⟨b,hb⟩) = g (⟨a,ha⟩ * ⟨b,hb⟩)
    rw [map_mul,map_mul,h,k]

end Evaluation

section Roots
variable {A B : Type} [CommRing A] [CommRing B]

/-- A single Newton correction in a square-zero extension. -/
private theorem lift_root (p : B →+* A) [IsLocalHom p] (surj : Function.Surjective p)
    (hp : RingHom.ker p ^ 2 = ⊥) (two : IsUnit (2 : A)) {x : A} (hx : IsUnit x)
    (t : B) (ht : p t = x^2) : ∃ y, p y = x ∧ y^2 = t := by
  obtain ⟨b,hb⟩ := surj x
  have h : IsUnit (2*b) := IsUnit.of_map p _ (by rw [map_mul,map_ofNat,hb]; exact two.mul hx)
  obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp h
  let e := (t-b^2)*w
  have he : p e = 0 := by simp only [e,map_mul,map_sub,map_pow,ht,hb,sub_self,zero_mul]
  have hn : e ∈ RingHom.ker p := he
  have he2 := Ideal.mul_mem_mul hn hn
  rw [← sq, ← sq, hp, Ideal.mem_bot] at he2
  have hc : 2*b*e = t-b^2 := by
    change 2*b*((t-b^2)*w) = _
    rw [mul_comm (t-b^2), ← mul_assoc, hw, one_mul]
  refine ⟨b+e,by rw [map_add,hb,he,add_zero],?_⟩
  linear_combination hc + he2

private theorem root_unique (p : B →+* A) [IsLocalHom p] (two : IsUnit (2 : A))
    {x : A} (hx : IsUnit x) {y z : B} (hy : p y = x) (hz : p z = x) (e : y^2 = z^2) : y = z := by
  have h : IsUnit (y+z) := IsUnit.of_map p _ (by rw [map_add,hy,hz,← two_mul]; exact two.mul hx)
  apply sub_eq_zero.mp
  apply h.mul_right_cancel
  rw [zero_mul, mul_comm, ← sq_sub_sq, e, sub_self]

/-- Which of the three varying projective directions serves as a parameter? -/
private inductive FreeDir | slope | c | d

private def FreeDir.pick (k : FreeDir) (u c d : A) : A :=
  match k with
  | .slope => u
  | .c => c
  | .d => d

private def FreeDir.good (k : FreeDir) (u c d : A) : Prop :=
  match k with
  | .slope => IsUnit c ∧ IsUnit d
  | .c => IsUnit u ∧ IsUnit d
  | .d => IsUnit u ∧ IsUnit c

private lemma choose_free [IsLocalRing A] {u c d : A} {m n : ℕ} (hm : IsUnit (m : A))
    (ec : c^2 = 1+u^2) (ed : d^2 = (m : A)+n*u^2) (hcd : IsUnit c ∨ IsUnit d) :
    ∃ k : FreeDir, k.good u c d := by
  have usq {a : A} (h : IsUnit (a^2)) : IsUnit a :=
    (IsUnit.mul_iff.mp (by rw [← sq]; exact h : IsUnit (a*a))).1
  by_cases hc : IsUnit c
  · by_cases hd : IsUnit d
    · exact ⟨.slope, hc, hd⟩
    · have e : IsUnit (d^2 + -(n*u^2)) := by rw [ed,add_neg_cancel_right]; exact hm
      have hu := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add e).resolve_left (fun h => hd (usq h))
      exact ⟨.d,usq (IsUnit.mul_iff.mp ((IsUnit.neg_iff _).mp hu)).2,hc⟩
  · have e : IsUnit (c^2 + -(u^2)) := by rw [ec,add_neg_cancel_right]; exact isUnit_one
    have hu := (IsLocalRing.isUnit_or_isUnit_of_isUnit_add e).resolve_left (fun h => hc (usq h))
    exact ⟨.c,usq ((IsUnit.neg_iff _).mp hu),hcd.resolve_left hc⟩

private theorem lift_triple (p : B →+* A) [IsLocalHom p] (surj : Function.Surjective p)
    (hp : RingHom.ker p ^ 2 = ⊥) (two : IsUnit (2 : A)) {u c d : A} {m n : ℕ}
    (hn : IsUnit (n : A)) (ec : c^2 = 1+u^2) (ed : d^2 = (m : A)+n*u^2)
    {k : FreeDir} (hk : k.good u c d) (v : B) (hv : p v = k.pick u c d) :
    ∃ U C D : B, p U = u ∧ p C = c ∧ p D = d ∧ C^2 = 1+U^2 ∧ D^2 = (m : B)+n*U^2 ∧
      k.pick U C D = v := by
  have lc (hc : IsUnit c) (U : B) (e : p U = u) :=
    lift_root p surj hp two hc (1+U^2) (by rw [map_add,map_one,map_pow,e,ec])
  have ld (hd : IsUnit d) (U : B) (e : p U = u) :=
    lift_root p surj hp two hd ((m : B)+n*U^2) (by rw [map_add,map_mul,map_natCast,map_natCast,map_pow,e,ed])
  cases k with
  | slope =>
    obtain ⟨C,hC,eC⟩ := lc hk.1 _ hv
    obtain ⟨D,hD,eD⟩ := ld hk.2 _ hv
    exact ⟨v,C,D,hv,hC,hD,eC,eD,rfl⟩
  | c =>
    change p v = c at hv
    obtain ⟨U,hU,eU⟩ := lift_root p surj hp two hk.1 (v^2-1)
      (by rw [map_sub,map_pow,map_one,hv,ec,add_sub_cancel_left])
    obtain ⟨D,hD,eD⟩ := ld hk.2 _ hU
    exact ⟨U,v,D,hU,hv,hD,by rw [eU,add_sub_cancel],eD,rfl⟩
  | d =>
    change p v = d at hv
    have hn' : IsUnit (n : B) := IsUnit.of_map p _ (by rw [map_natCast]; exact hn)
    obtain ⟨w,hw⟩ := isUnit_iff_exists_inv.mp hn'
    have hw' := congrArg p hw
    rw [map_mul,map_natCast,map_one] at hw'
    obtain ⟨U,hU,eU⟩ := lift_root p surj hp two hk.1 (w*(v^2-m)) (by
      rw [map_mul,map_sub,map_pow,hv,ed,map_natCast,add_sub_cancel_left,← mul_assoc,
        mul_comm (p w),hw',one_mul])
    obtain ⟨C,hC,eC⟩ := lc hk.2 _ hU
    exact ⟨U,C,v,hU,hC,hv,eC,by rw [eU,← mul_assoc,hw,one_mul,add_sub_cancel],rfl⟩

end Roots

section Directions
variable {A B : Type} [CommRing A] [CommRing B]

private theorem triple_unique (p : B →+* A) [IsLocalHom p] (a b : A →+* B)
    (ha : p.comp a = RingHom.id A) (hb : p.comp b = RingHom.id A)
    (two : IsUnit (2 : A)) {u c d : A} {m n : ℕ} (hn : IsUnit (n : A))
    (ec : c^2 = 1+u^2) (ed : d^2 = (m : A)+n*u^2) {k : FreeDir} (hk : k.good u c d)
    (e : a (k.pick u c d) = b (k.pick u c d)) : a u = b u ∧ a c = b c ∧ a d = b d := by
  have root (x : A) (hx : IsUnit x) (ex : a (x^2) = b (x^2)) : a x = b x :=
    root_unique p two hx (RingHom.congr_fun ha x) (RingHom.congr_fun hb x)
      (by rw [← map_pow,← map_pow,ex])
  have cc (hc : IsUnit c) (eu : a u = b u) : a c = b c :=
    root c hc (by simp only [ec,map_add,map_one,map_pow,eu])
  have dd (hd : IsUnit d) (eu : a u = b u) : a d = b d :=
    root d hd (by simp only [ed,map_add,map_natCast,map_mul,map_pow,eu])
  cases k with
  | slope => exact ⟨e, cc hk.1 e, dd hk.2 e⟩
  | c =>
    change a c = b c at e
    have eu := root u hk.1 (by
      have h := congrArg (fun z => z^2) e
      rw [← map_pow,← map_pow,ec,map_add,map_add,map_one,map_one] at h
      exact add_left_cancel h)
    exact ⟨eu,e,dd hk.2 eu⟩
  | d =>
    change a d = b d at e
    have eu := root u hk.1 (by
      apply (hn.map a).mul_left_cancel
      have h := congrArg (fun z => z^2) e
      rw [← map_pow,← map_pow,ed] at h
      simp only [map_add,map_mul,map_natCast] at h ⊢
      exact add_left_cancel h)
    exact ⟨eu,cc hk.2 eu,e⟩

private def constCoeff : Axis → ℕ | .a => 1 | .b => 2
private def slopeCoeff : Axis → ℕ | .a => 2 | .b => 1

private def rays (u c d : A) : Ray → A
  | .a => match i with | .a => 1 | .b => u
  | .b => match i with | .a => u | .b => 1
  | .c => c
  | .d => d

private lemma rays_main (u c d : A) : rays i u c d (mainRay i) = 1 := by cases i <;> rfl
private lemma rays_slope (u c d : A) : rays i u c d (slopeRay i) = u := by cases i <;> rfl

private lemma rays_eq (g : Chart i →+* A) (j : Ray) :
    rays i (g (direction i (slopeRay i))) (g (direction i .c)) (g (direction i .d)) j =
      g (direction i j) := by
  cases i <;> cases j <;> simp only [rays,slopeRay,direction_a,direction_b,map_one]

private lemma rays_equations {u c d : A} (hc : c^2 = 1+u^2)
    (hd : d^2 = (constCoeff i : A)+slopeCoeff i*u^2) :
    let v := rays i u c d
    (v .c)^2 = (v .a)^2 + (v .b)^2 ∧ (v .d)^2 = (v .a)^2 + 2*(v .b)^2 := by
  cases i <;> simp only [rays,constCoeff,slopeCoeff,Nat.cast_one,Nat.cast_ofNat,
    one_pow,one_mul,mul_one] at hd ⊢
  · exact ⟨hc,hd⟩
  · exact ⟨hc.trans (add_comm ..),hd.trans (add_comm ..)⟩

private lemma chart_directions [IsLocalRing A] (g : Chart i →+* A) :
    let u := g (direction i (slopeRay i))
    let c := g (direction i .c)
    let d := g (direction i .d)
    IsUnit (2 : A) ∧ IsUnit (slopeCoeff i : A) ∧ c^2 = 1+u^2 ∧
      d^2 = (constCoeff i : A)+slopeCoeff i*u^2 ∧ ∃ k : FreeDir, k.good u c d := by
  have two : IsUnit (2 : A) := by
    simpa only [map_ofNat] using (downstairs_two_unit i).map
      (g.comp (algebraMap (Downstairs i) (Chart i)))
  have hm : IsUnit (constCoeff i : A) := by cases i <;> simp [constCoeff,two]
  have hn : IsUnit (slopeCoeff i : A) := by cases i <;> simp [slopeCoeff,two]
  have ec : g (direction i .c)^2 = 1+g (direction i (slopeRay i))^2 := by
    rw [← map_pow,(directions_sq i).1,map_add,map_pow,map_pow]
    cases i <;> simp [slopeRay,direction_a,direction_b,add_comm]
  have ed : g (direction i .d)^2 = (constCoeff i : A)+slopeCoeff i*g (direction i (slopeRay i))^2 := by
    rw [← map_pow,(directions_sq i).2,map_add,map_pow,map_mul,map_ofNat,map_pow]
    cases i <;> simp [slopeRay,direction_a,direction_b,constCoeff,slopeCoeff,add_comm]
  refine ⟨two,hn,ec,ed,choose_free hm ec ed ?_⟩
  have cop := (coprime_squares i).map (g.comp (algebraMap (Downstairs i) (Chart i)))
  change IsCoprime (g (direction i .c ^ 2)) (g (direction i .d ^ 2)) at cop
  rw [map_pow,map_pow] at cop
  obtain ⟨a,b,e⟩ := cop
  rw [sq,sq] at e
  exact (IsLocalRing.isUnit_or_isUnit_of_isUnit_add (e.symm ▸ isUnit_one :
    IsUnit (a * _ + b * _))).imp (fun h => (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).2).1)
      (fun h => (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp h).2).1)

end Directions

section LocalCoordinates
variable {A B : Type} [CommRing A] [CommRing B]

private lemma chart_open (g : Chart i →+* A) :
    IsUnit (g (time i) * (1-g (time i))) ∧
    IsUnit (denom (g (radius i) * g (direction i .a)) (g (radius i) * g (direction i .b))) := by
  let f := g.comp (pullback i)
  obtain ⟨ht,_,_,hw⟩ := BaseChange.map_equations _ _ (coord_equations parameter) f
  constructor
  · change IsUnit (f (coord parameter .t) * (1-f (coord parameter .t)))
    rw [ht]
    exact (parameter_unit.map _).map f
  · rw [radius,← map_mul,← map_mul,radial_direction,radial_direction]
    exact IsUnit.of_mul_eq_one _ hw

private lemma lift_chart (g : Chart i →+* A) (p : B →+* A) [IsLocalHom p]
    (r : sixthRing →+* B) (t s U C D : B) (et : p t = g (time i)) (es : p s = g (radius i))
    (hU : p U = g (direction i (slopeRay i))) (hC : p C = g (direction i .c))
    (hD : p D = g (direction i .d)) (ec : C^2 = 1+U^2)
    (ed : D^2 = (constCoeff i : B)+slopeCoeff i*U^2) :
    ∃ G : Chart i →+* B, p.comp G = g ∧ G (time i) = t ∧ G (radius i) = s ∧
      G (direction i (slopeRay i)) = U ∧ G (direction i .c) = C ∧ G (direction i .d) = D := by
  let v := rays i U C D
  have hv (j : Ray) : p (v j) = g (direction i j) := by
    rw [← rays_eq i g j,← hU,← hC,← hD]
    cases i <;> cases j <;> simp only [v,rays,map_one]
  obtain ⟨ht,hw⟩ := chart_open i g
  have ht' : IsUnit (t*(1-t)) := IsUnit.of_map p _ (by rw [map_mul,map_sub,map_one,et]; exact ht)
  have hw' : IsUnit (denom (s*v .a) (s*v .b)) := IsUnit.of_map p _ (by
    simpa only [denom,map_mul,map_sub,map_add,map_pow,map_one,map_ofNat,es,hv] using hw)
  obtain ⟨ce,de⟩ := rays_equations i ec ed
  obtain ⟨G,hGt,hGs,hG⟩ := evaluate i r t s v ht' (rays_main i _ _ _) ce de hw'
  refine ⟨G,chart_hom_ext i _ _ ?_ ?_ ?_,hGt,hGs,(hG _).trans (rays_slope i _ _ _),hG .c,hG .d⟩
  · rw [RingHom.comp_apply,hGt,et]
  · rw [RingHom.comp_apply,hGs,es]
  · intro j
    rw [RingHom.comp_apply,hG,hv]

/-- The time, the radius and one of the three varying directions form an
étale coordinate system at any localization of the actual chart ring. -/
private theorem formal_coordinates [IsLocalRing A] (g : Chart i →+* A) (hg : g.FormallyEtale) :
    ∃ z : Fin 3 → A, (g.comp (upScalars i)).FormalChart z := by
  let u := g (direction i (slopeRay i))
  let c := g (direction i .c)
  let d := g (direction i .d)
  obtain ⟨two,hn,ec,ed,k,hk⟩ := chart_directions i g
  refine ⟨![g (time i),g (radius i),k.pick u c d],RingHom.formalChart_iff.mpr
    ⟨RingHom.FormalCoord.of_lift ?_,RingHom.UnramCoord.of_ext ?_⟩⟩
  · intro B inst p surj hp r _ v hv
    have := RingHom.isLocalRing_of_thickening p surj ⟨2,hp⟩
    have := IsLocalHom.of_surjective p surj
    obtain ⟨U,C,D,hU,hC,hD,eC,eD,e⟩ := lift_triple p surj hp two hn ec ed hk (v 2) (hv 2)
    obtain ⟨G,hG,ht,hs,hu,hc,hd⟩ := lift_chart i g p r (v 0) (v 1) U C D
      (hv 0) (hv 1) hU hC hD eC eD
    obtain ⟨b,hb,he⟩ := hg.formallySmooth.lift surj ⟨2,hp⟩ (r := G) (a := RingHom.id A) hG
    have he' (x) : b (g x) = G x := RingHom.congr_fun he x
    refine ⟨b,hb,base_ext _ _,?_⟩
    intro j
    fin_cases j
    · exact (he' _).trans ht
    · exact (he' _).trans hs
    · change b (k.pick u c d) = v 2
      cases k <;> simp only [FreeDir.pick,u,c,d,he',hu,hc,hd] at e ⊢ <;> exact e
  · intro B inst p hp a b ha hb _ hv
    have surj : Function.Surjective p := fun y => ⟨a y,RingHom.congr_fun ha y⟩
    have := RingHom.isLocalRing_of_thickening p surj ⟨2,hp⟩
    have := IsLocalHom.of_surjective p surj
    apply hg.formallyUnramified.ext ⟨2,hp⟩ (ha.trans hb.symm)
    obtain ⟨eu,ec',ed'⟩ := triple_unique p a b ha hb two hn ec ed hk (hv 2)
    refine chart_hom_ext i _ _ (hv 0) (hv 1) (fun j => ?_)
    rw [RingHom.comp_apply,RingHom.comp_apply,← rays_eq i g j]
    cases i <;> cases j <;> simp only [rays,map_one,eu,ec',ed']

end LocalCoordinates

/-- The actual, unquotiented blowup charts are smooth of relative dimension
three over ℤ[1/6], before base change to ℂ. -/
theorem smoothN_arithmetic_cover : SmoothN
    (projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing)) 3 := by
  have he : Sp.map (upScalars i) =
      projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing) := by
    rw [upScalars,downScalars,Sp.map_comp,Sp.map_comp]
    rfl
  rw [← he]
  have := (Sp.fp_map_iff _).mpr (finite_chart i).1
  have h (x : Sp (Chart i)) : ∃ z : Fin 3 → (Sp (Chart i)).Os x,
      (Sp.map (upScalars i)).Chart x z := by
    obtain ⟨z,hz⟩ := formal_coordinates i _ (Sp.formallyEtale_ptOs x)
    refine ⟨z, Sp.chart_iff.mpr ⟨Scheme.Hom.fpAt ..,?_⟩⟩
    rw [Sp.map_pt,Sp.toRingHom_pt]
    exact hz
  exact ⟨Scheme.Hom.smooth_iff_forall_smoothAt.mpr (fun x => (h x).choose_spec.smoothAt),
    fun x => (h x).choose_spec.rdim.trans (Nat.card_fin 3)⟩

open CategoryTheory.Limits ComplexFibre

private theorem quotient_square : IsPullback (chartMap i) (πY i)
    (resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing))
    (Sp.map (algebraMap sixthRing ℂ)) :=
  (IsPullback.of_hasPullback (resolutionMap i) base).paste_vert
    (Sp.pb_tensor sixthRing ℂ QuotientRing).flip

private theorem upper_square : IsPullback (blowupMap i) (πU i)
    (projection i ≫ resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing))
    (Sp.map (algebraMap sixthRing ℂ)) :=
  (IsPullback.of_hasPullback (projection i) (chartMap i)).paste_vert (quotient_square i)

/-- The complex cover, with the entire exceptional divisor included. -/
theorem smoothN_πU : SmoothN (πU i) 3 := by
  have h := smoothN_arithmetic_cover i
  have := h.smooth
  exact ⟨MorphismProperty.of_isPullback (P := @Smooth) (upper_square i) h.smooth,
    fun x => (Scheme.Hom.rdim_baseChange (upper_square i) x).trans (h.rdim _)⟩

/-- Unconditional smoothness and relative dimension for each invariant
resolution chart used in the discrepancy computation. -/
theorem smoothN_πY : SmoothN (πY i) 3 := by
  have hf : LocallyOfFinitePresentation
      (resolutionMap i ≫ Sp.map (algebraMap sixthRing QuotientRing)) := by
    have h := (Sp.fp_map_iff _).mpr (finite_chart i).2
    rw [downScalars,Sp.map_comp] at h
    exact h
  have : LocallyOfFinitePresentation (πY i) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) (quotient_square i) hf
  obtain ⟨_,he,hs⟩ := forget_finite_etale i
  exact smooth_down (forget i) (πY i) (smoothN_πU i)

/-- The discriminant cuts a Cartier divisor on either complex quotient chart. -/
theorem Delta_cartier_unconditional : (Delta i).IsCartier :=
  Delta_cartier i (smoothN_πY i)

/-- The squared logarithmic canonical bundle on either complex quotient chart
is trivial. This removes the smoothness premise from `ConeDiscrepancy`. -/
theorem log_bicanonical_trivial_unconditional :
    ((canonical (πY i) * cartierLine (E i))^2).Isomorphic 1 :=
  log_bicanonical_trivial i (smoothN_πY i)

end Q478.Cone.QuotientModel.Resolution.ComplexCharts
