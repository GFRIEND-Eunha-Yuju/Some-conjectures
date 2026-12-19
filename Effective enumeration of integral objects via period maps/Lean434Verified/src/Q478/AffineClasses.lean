import Q478.KummerForms

/-!
# The rational isomorphism classes in Example 5.2

A rational pair consists of a rational point of the Legendre chart and an affine
μ₂-torsor on an arbitrary rational algebra. Eligibility asks for an integral point
and an integral torsor inducing the two factors. Neither a choice of extensions nor
a choice of Kummer equation enters the isomorphism relation.

`affineClassesEquiv` sends each entry of `representatives` to its rational isomorphism
class. `affineClasses_card` counts the quotient of all eligible pairs.
-/

namespace Q478.Twelve

noncomputable section

universe u

/-! ## Rational points of the affine chart -/

/-- Rational points of the chart over `ℤ[1/2]`. -/
abbrev RationalLegendrePoint := LegendreRing →ₐ[DyadicInt] ℚ

/-- Compose an integral point with the inclusion into the generic field. -/
def genericPoint (g : LegendreRing →ₐ[DyadicInt] DyadicInt) : RationalLegendrePoint :=
  (Algebra.ofId DyadicInt ℚ).comp g

/-- The entire rational point extends over the integral base. -/
def RationalLegendrePoint.Extends (f : RationalLegendrePoint) : Prop :=
  ∃ g : LegendreRing →ₐ[DyadicInt] DyadicInt, genericPoint g = f

theorem rational_legendre_point_ext {f g : RationalLegendrePoint}
    (h : f legendreCoord = g legendreCoord) : f = g := by
  apply IsLocalization.algHom_ext (Submonoid.powers legendreDen)
  exact Polynomial.algHom_ext h

theorem genericPoint_injective : Function.Injective genericPoint := by
  intro f g h
  exact legendre_point_ext (Subtype.ext (DFunLike.congr_fun h legendreCoord))

theorem RationalLegendrePoint.extends_iff (f : RationalLegendrePoint) :
    f.Extends ↔ IntegralParameter (f legendreCoord) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, rational_legendre_point_ext hg⟩

/-! ## Equivariant isomorphism of arbitrary affine torsors -/

namespace AffineMuTwoTorsor

variable {R A B C : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

/-- An algebra isomorphism whose pullback on points intertwines the two μ₂-actions
on every test algebra. -/
def EquivIso (P : AffineMuTwoTorsor R A) (Q : AffineMuTwoTorsor R B) : Prop :=
  ∃ e : A ≃ₐ[R] B, ∀ (T : Type u) [CommRing T] [Algebra R T] (u : T) (hu : u ^ 2 = 1)
    (f : B →ₐ[R] T), (Q.act u hu f).comp e.toAlgHom = P.act u hu (f.comp e.toAlgHom)

theorem EquivIso.refl (P : AffineMuTwoTorsor R A) : P.EquivIso P :=
  ⟨AlgEquiv.refl, fun _ _ _ _ _ _ ↦ rfl⟩

variable {P : AffineMuTwoTorsor R A} {Q : AffineMuTwoTorsor R B} {U : AffineMuTwoTorsor R C}

theorem EquivIso.symm (h : P.EquivIso Q) : Q.EquivIso P := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, ?_⟩
  intro T _ _ u hu f
  let f' := f.comp e.symm.toAlgHom
  have hf : f'.comp e.toAlgHom = f := by ext; simp [f']
  have he' := he T u hu f'
  rw [hf] at he'
  apply AlgHom.ext
  intro x
  have hx := DFunLike.congr_fun he' (e.symm x)
  rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at hx
  exact hx.symm

theorem EquivIso.trans (h : P.EquivIso Q) (k : Q.EquivIso U) : P.EquivIso U := by
  obtain ⟨e, he⟩ := h
  obtain ⟨g, hg⟩ := k
  refine ⟨e.trans g, ?_⟩
  intro T _ _ u hu f
  change ((U.act u hu f).comp g.toAlgHom).comp e.toAlgHom =
    P.act u hu ((f.comp g.toAlgHom).comp e.toAlgHom)
  rw [hg, he]

theorem kummer_equivIso_iff {a : R} (ha : IsUnit a) (P : AffineMuTwoTorsor R A) :
    (kummerTorsor ha).EquivIso P ↔ P.HasModel a := Iff.rfl

end AffineMuTwoTorsor

/-! ## The eligible rational pairs and their quotient -/

/-- A rational point of the chart together with an affine μ₂-torsor over `ℚ`. -/
structure RationalAffinePair where
  point : RationalLegendrePoint
  A : Type
  [ring : CommRing A]
  [alg : Algebra ℚ A]
  torsor : AffineMuTwoTorsor ℚ A

attribute [instance] RationalAffinePair.ring RationalAffinePair.alg

namespace RationalAffinePair

/-- Both factors extend to `ℤ[1/2]`, without any choice of extensions. -/
def Eligible (X : RationalAffinePair) : Prop := X.point.Extends ∧ X.torsor.Extends

/-- Isomorphism in the product fixes the chart point and acts on the torsor. -/
def IsIso (X Y : RationalAffinePair) : Prop :=
  X.point = Y.point ∧ X.torsor.EquivIso Y.torsor

theorem isIso_equivalence : Equivalence IsIso where
  refl X := ⟨rfl, .refl X.torsor⟩
  symm h := ⟨h.1.symm, h.2.symm⟩
  trans h k := ⟨h.1.trans k.1, h.2.trans k.2⟩

theorem Eligible.j_eq {X : RationalAffinePair} (h : X.Eligible) :
    legendreJ (X.point legendreCoord) = 1728 :=
  integral_parameter_j _ (X.point.extends_iff.mp h.1)

end RationalAffinePair

/-- Eligible pairs retain the full rational point and the full affine torsor. -/
abbrev EligibleAffinePair := {X : RationalAffinePair // X.Eligible}

/-- Equivalence relation on eligible pairs given by rational isomorphism. -/
def affineSetoid : Setoid EligibleAffinePair where
  r X Y := X.val.IsIso Y.val
  iseqv := RationalAffinePair.isIso_equivalence.comap Subtype.val

/-- The rational isomorphism classes of eligible pairs in Example 5.2. -/
abbrev AffineClasses := Quotient affineSetoid

def affineClassOf (X : EligibleAffinePair) : AffineClasses := Quotient.mk affineSetoid X

theorem affineClassOf_eq_iff (X Y : EligibleAffinePair) :
    affineClassOf X = affineClassOf Y ↔ X.val.IsIso Y.val :=
  @Quotient.eq _ affineSetoid X Y

/-! ## Realization of the list -/

abbrev AffineEntry := {p // p ∈ representatives}

/-- The chart point of coordinate `p.1`, paired with the root algebra `z² = p.2`. -/
def listedAffinePair (p : AffineEntry) : EligibleAffinePair :=
  let h := affine_twelve_classes.2.2.1 p.val p.property
  ⟨{ point := genericPoint h.1.choose
     A := KummerAlg p.val.2
     torsor := kummerTorsor h.2.2.choose }, ⟨_, rfl⟩, h.2.2.choose_spec⟩

theorem listedAffinePair_coord (p : AffineEntry) :
    (listedAffinePair p).val.point legendreCoord = p.val.1 :=
  (affine_twelve_classes.2.2.1 p.val p.property).1.choose_spec

theorem listedAffinePair_isIso_iff (p : AffineEntry) (X : RationalAffinePair) :
    (listedAffinePair p).val.IsIso X ↔
      p.val.1 = X.point legendreCoord ∧ X.torsor.HasModel p.val.2 := by
  refine and_congr ?_ Iff.rfl
  rw [← listedAffinePair_coord p]
  exact ⟨fun h ↦ DFunLike.congr_fun h _, rational_legendre_point_ext⟩

/-- For an arbitrary rational pair, eligibility is equivalent to being isomorphic to
exactly one member of the list, with no chosen equation for its torsor. -/
theorem RationalAffinePair.eligible_iff (X : RationalAffinePair) :
    X.Eligible ↔ ∃! p : AffineEntry, (listedAffinePair p).val.IsIso X := by
  rw [Eligible, X.point.extends_iff, X.torsor.generic_exactly_once]
  constructor
  · rintro ⟨p, ⟨hp, he⟩, huniq⟩
    refine ⟨⟨p, hp⟩, (listedAffinePair_isIso_iff _ X).mpr he, ?_⟩
    intro q hq
    exact Subtype.ext (huniq q.val ⟨q.property, (listedAffinePair_isIso_iff q X).mp hq⟩)
  · rintro ⟨p, hp, huniq⟩
    refine ⟨p.val, ⟨p.property, (listedAffinePair_isIso_iff p X).mp hp⟩, ?_⟩
    rintro q ⟨hq, he⟩
    exact congrArg Subtype.val (huniq ⟨q, hq⟩ ((listedAffinePair_isIso_iff _ X).mpr he))

/-- Rational isomorphism preserves the existence of extensions of both factors. -/
theorem RationalAffinePair.IsIso.eligible_iff {X Y : RationalAffinePair} (h : X.IsIso Y) :
    X.Eligible ↔ Y.Eligible := by
  rw [X.eligible_iff, Y.eligible_iff]
  exact existsUnique_congr fun _ ↦
    ⟨fun k ↦ isIso_equivalence.trans k h,
      fun k ↦ isIso_equivalence.trans k (isIso_equivalence.symm h)⟩

/-- The rational class of the actual pair attached to a list entry. -/
def listedAffineClass (p : AffineEntry) : AffineClasses := affineClassOf (listedAffinePair p)

theorem listedAffineClass_bijective : Function.Bijective listedAffineClass := by
  rw [Function.bijective_iff_existsUnique]
  intro c
  refine Quotient.inductionOn c ?_
  intro X
  exact (existsUnique_congr fun p ↦ affineClassOf_eq_iff (listedAffinePair p) X).mpr
    (X.val.eligible_iff.mp X.property)

/-- The list of pairs `(t,a)` classifies the eligible rational objects up to isomorphism. -/
def affineClassesEquiv : AffineEntry ≃ AffineClasses :=
  Equiv.ofBijective listedAffineClass listedAffineClass_bijective

/-- Recognize the class of a given rational pair by its coordinate and its equation. -/
theorem affineClassesEquiv_eq_iff (p : AffineEntry) (X : EligibleAffinePair) :
    affineClassesEquiv p = affineClassOf X ↔
      p.val.1 = X.val.point legendreCoord ∧ X.val.torsor.HasModel p.val.2 :=
  (affineClassOf_eq_iff (listedAffinePair p) X).trans (listedAffinePair_isIso_iff p X.val)

/-- Index the classes in the order of the list in `Twelve`. -/
def affineClassesFinEquiv : Fin 12 ≃ AffineClasses :=
  (List.Nodup.getEquiv representatives list_check.2).trans affineClassesEquiv

theorem affineClasses_card : Nat.card AffineClasses = 12 := by
  rw [← Nat.card_congr affineClassesFinEquiv, Nat.card_fin]

/-! ## Comparison with the integral square-class description -/

/-- Identify the integral chart times the unit square classes with the rational quotient. -/
def integralToAffineClasses : IntegralClasses ≃ AffineClasses :=
  integralClassesEquiv.symm.trans affineClassesEquiv

/-- The comparison sends `(g,[a])` to the generic point of `g` paired with `z² = a`,
up to rational equivariant isomorphism. -/
theorem integralToAffineClasses_eq_iff (g : LegendreRing →ₐ[DyadicInt] DyadicInt)
    (a : DyadicIntˣ) (X : EligibleAffinePair) :
    integralToAffineClasses (g, (a : UnitSquareClasses)) = affineClassOf X ↔
      genericPoint g = X.val.point ∧ X.val.torsor.HasModel ((a : DyadicInt) : ℚ) := by
  let p := integralClassesEquiv.symm (g, (a : UnitSquareClasses))
  have h : listedClass p = (g, (a : UnitSquareClasses)) := integralClassesEquiv.apply_symm_apply _
  obtain ⟨ht, w, hw⟩ := (listedClass_eq_iff p g a).mp h
  have hk : KummerIso ((a : DyadicInt) : ℚ) p.val.2 :=
    (kummerIso_iff _ _).mpr ⟨w, (w.isUnit.map dyadicRing.val).ne_zero, hw⟩
  change affineClassesEquiv p = affineClassOf X ↔ _
  rw [affineClassesEquiv_eq_iff, ht]
  refine and_congr ?_ ?_
  · exact ⟨fun he ↦ rational_legendre_point_ext he, fun he ↦ DFunLike.congr_fun he legendreCoord⟩
  · exact ⟨fun hp ↦ (X.val.torsor.hasModel_iff hp _).mpr hk,
      fun ha ↦ (X.val.torsor.hasModel_iff ha _).mpr hk.symm⟩

end

end Q478.Twelve
