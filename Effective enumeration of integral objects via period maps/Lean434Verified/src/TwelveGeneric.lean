import TwelveStack
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Example 5.2. Restriction to the generic fibre

Restrict the integral action itself to rational test algebras. An isomorphism on
these tests consists of natural equivariant bijections. Evaluation on the
universal point identifies the comparison with an affine torsor with scalar
extension of coordinate rings. No Kummer equation is part of a rational input.
-/

noncomputable section
namespace Q478.Twelve.TwelveGeneric

open TwelveStack
open scoped TensorProduct

set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
local notation "R" => DyadicInt

abbrev Compat (S K A : Type) [CommRing S] [CommRing K] [CommRing A]
    [Algebra S K] [Algebra K A] [Algebra S A] := IsScalarTower S K A

/-- Point and action data over the generic field. We keep the compatible
`R`-algebra structures explicit so restriction uses the very same test rings. -/
structure GenericAction where
  obj (A : Type) [CommRing A] [Algebra ℚ A] [Algebra R A] [Compat R ℚ A] : Type
  map : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra R A] [Algebra R B] [Compat R ℚ A] [Compat R ℚ B],
    (A →ₐ[ℚ] B) → obj A → obj B
  act : ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra R A] [Compat R ℚ A],
    (u : A) → u ^ 2 = 1 → obj A → obj A

def restrict (P : Action) : GenericAction where
  obj A _ _ _ _ := P.obj A
  map := by
    intro A B _ _ _ _ _ _ ta tb i
    exact P.map (i.restrictScalars R)
  act := P.act

variable {B : Type} [CommRing B] [Algebra ℚ B]

def points (P : AffineMuTwoTorsor ℚ B) : GenericAction where
  obj A _ _ _ _ := B →ₐ[ℚ] A
  map i f := i.comp f
  act := P.act

/-- Isomorphisms are tested on all rational algebras, including nonsplit tests. -/
structure GenericIso (P Q : GenericAction) where
  app : ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra R A] [Compat R ℚ A],
    P.obj A ≃ Q.obj A
  natural : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
    [Algebra R A] [Algebra R B] [Compat R ℚ A] [Compat R ℚ B]
    (i : A →ₐ[ℚ] B) (x : P.obj A), app B (P.map i x) = Q.map i (app A x)
  equivariant : ∀ {A : Type} [CommRing A] [Algebra ℚ A] [Algebra R A] [Compat R ℚ A]
    (u : A) (hu : u ^ 2 = 1) (x : P.obj A), app A (P.act u hu x) = Q.act u hu (app A x)

namespace GenericIso
variable {P Q D : GenericAction}

def refl (P : GenericAction) : GenericIso P P :=
  ⟨fun _ ↦ Equiv.refl _, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

def symm (e : GenericIso P Q) : GenericIso Q P where
  app A _ _ _ _ := (e.app A).symm
  natural i x := by
    apply (e.app _).injective
    rw [Equiv.apply_symm_apply, e.natural, Equiv.apply_symm_apply]
  equivariant u hu x := by
    apply (e.app _).injective
    rw [Equiv.apply_symm_apply, e.equivariant, Equiv.apply_symm_apply]

def trans (e : GenericIso P Q) (d : GenericIso Q D) : GenericIso P D where
  app A _ _ _ _ := (e.app A).trans (d.app A)
  natural i x := by simp only [Equiv.trans_apply, e.natural, d.natural]
  equivariant u hu x := by simp only [Equiv.trans_apply, e.equivariant, d.equivariant]

end GenericIso

def restrictIso {P Q : Action} (e : EquivariantIso P Q) : GenericIso (restrict P) (restrict Q) :=
  ⟨fun A ↦ e.app A, by intro A B _ _ _ _ _ _ ta tb i x; exact e.natural (i.restrictScalars R) x,
    fun u h x ↦ e.equivariant u h x⟩

/-- Yoneda on the rational algebra `B` recovers the ring map from the comparison. -/
theorem roots_iff (P : AffineMuTwoTorsor ℚ B) (a : Rˣ) :
    Nonempty (GenericIso (points P) (restrict (roots a))) ↔ P.HasModel ((a : R) : ℚ) := by
  let : Algebra R B := Algebra.compHom B (algebraMap R ℚ)
  let : Compat R ℚ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have ha : (kummerTorsor a.isUnit).HasModel a :=
    (kummerTorsor_hasModel_iff a.isUnit a).mpr ((kummerIso_iff_unit _ _).mpr ⟨1, by simp⟩)
  refine Iff.trans ?_ ((kummerTorsor a.isUnit).isScalarExtension_iff P ha)
  constructor
  · rintro ⟨e⟩
    let i : KummerAlg (a : R) →ₐ[R] B := e.app B (AlgHom.id ℚ B)
    refine ⟨i, ?_⟩
    intro T _ _ _ _
    have h (f : B →ₐ[ℚ] T) : (f.restrictScalars R).comp i = e.app T f :=
      (e.natural f (AlgHom.id ℚ B)).symm
    refine ⟨?_, ?_⟩
    · change Function.Bijective (fun f : B →ₐ[ℚ] T ↦ (f.restrictScalars R).comp i)
      rw [funext h]
      exact (e.app T).bijective
    · intro u hu f
      rw [h, h]
      exact e.equivariant u hu f
  · rintro ⟨i, hi⟩
    exact ⟨⟨by intro A _ _ _ ta; exact Equiv.ofBijective _ (hi A).1, fun _ _ ↦ rfl,
      by intro A _ _ _ ta u hu f; exact (hi A).2 u hu f⟩⟩

/-- The comparison does not depend on the chosen integral Kummer presentation. -/
theorem model_iff (F : Torsor) (P : AffineMuTwoTorsor ℚ B) {a : Rˣ}
    (i : EquivariantIso F.action (roots a)) :
    Nonempty (GenericIso (points P) (restrict F.action)) ↔ P.HasModel ((a : R) : ℚ) := by
  rw [← roots_iff]
  exact ⟨fun ⟨e⟩ ↦ ⟨e.trans (restrictIso i)⟩, fun ⟨e⟩ ↦ ⟨e.trans (restrictIso i.symm)⟩⟩

/-! ## Comparison before quotienting -/

abbrev GenericPair := RationalLegendrePoint × GenericAction

def fibre (X : StackPair) : GenericPair := (genericPoint X.1, restrict X.2.action)

def affine (Y : RationalAffinePair) : GenericPair := (Y.point, points Y.torsor)

def Same (X Y : GenericPair) : Prop := X.1 = Y.1 ∧ Nonempty (GenericIso X.2 Y.2)

theorem same_equivalence : Equivalence Same where
  refl X := ⟨rfl, ⟨GenericIso.refl X.2⟩⟩
  symm := fun ⟨h, ⟨e⟩⟩ ↦ ⟨h.symm, ⟨e.symm⟩⟩
  trans := fun ⟨h, ⟨e⟩⟩ ⟨k, ⟨d⟩⟩ ↦ ⟨h.trans k, ⟨e.trans d⟩⟩

/-- Extension is essential membership in the image of restriction, before
choosing a representing algebra or even requiring one in the input. -/
def Extends (Y : GenericPair) : Prop := ∃ X : StackPair, Same (fibre X) Y

theorem fibre_affine_iff (X : StackPair) (Y : RationalAffinePair) {a : Rˣ}
    (i : EquivariantIso X.2.action (roots a)) :
    Same (fibre X) (affine Y) ↔ genericPoint X.1 = Y.point ∧ Y.torsor.HasModel ((a : R) : ℚ) := by
  rw [← model_iff X.2 Y.torsor i]
  exact and_congr Iff.rfl ⟨fun ⟨e⟩ ↦ ⟨e.symm⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩⟩

/-- The intrinsic extension test agrees with the affine scalar-extension test. -/
theorem affine_extends_iff (Y : RationalAffinePair) : Extends (affine Y) ↔ Y.Eligible := by
  constructor
  · rintro ⟨X, h⟩
    obtain ⟨a, _, ⟨i⟩⟩ := X.2.representable
    obtain ⟨hp, hm⟩ := (fibre_affine_iff X Y i).mp h
    exact ⟨⟨X.1, hp⟩, Y.torsor.extends_iff.mpr ⟨a, hm⟩⟩
  · rintro ⟨⟨g, hg⟩, h⟩
    obtain ⟨a, ha⟩ := Y.torsor.extends_iff.mp h
    exact ⟨(g, kummer a), (fibre_affine_iff (g, kummer a) Y (a := a)
      (EquivariantIso.refl _)).mpr ⟨hg, ha⟩⟩

theorem value_iff (X : StackPair) (Y : EligibleAffinePair) :
    Same (fibre X) (affine Y.val) ↔ integralToAffineClasses (integralValue X) = affineClassOf Y := by
  obtain ⟨a, _, ⟨i⟩⟩ := X.2.representable
  rw [fibre_affine_iff X Y.val i, integralValue, X.2.squareClass_eq ⟨i⟩,
    integralToAffineClasses_eq_iff]

/-- Every restriction has a representative among the original rational equations. -/
theorem exists_row (X : StackPair) : ∃ p : AffineEntry, Same (fibre X) (affine (listedAffinePair p).val) := by
  obtain ⟨p, hp⟩ := listedAffineClass_bijective.surjective (integralToAffineClasses (integralValue X))
  exact ⟨p, (value_iff X (listedAffinePair p)).mpr hp.symm⟩

/-- Restricting to rational tests reflects isomorphism for arbitrary integral objects. -/
theorem generic_iff (X Y : StackPair) : Same (fibre X) (fibre Y) ↔ Isomorphic X Y := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_row Y
    exact (isomorphic_iff X Y).mpr (integralToAffineClasses.injective
      (((value_iff X (listedAffinePair p)).mp (same_equivalence.trans h hp)).trans
        ((value_iff Y (listedAffinePair p)).mp hp).symm))
  · rintro ⟨h, ⟨e⟩⟩
    exact ⟨congrArg genericPoint h, ⟨restrictIso e⟩⟩

theorem row_affine (p : AffineEntry) : Same (fibre (entry p)) (affine (listedAffinePair p).val) := by
  rw [value_iff (entry p) (listedAffinePair p), entry_value]
  change affineClassesEquiv (integralClassesEquiv.symm (integralClassesEquiv p)) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The list is complete and irredundant for the full essential image, even
for an input specified only by its point functor and action. -/
theorem extends_iff_unique (Y : GenericPair) : Extends Y ↔
    ∃! p : AffineEntry, Same (fibre (entry p)) Y := by
  constructor
  · rintro ⟨X, h⟩
    obtain ⟨p, hp, hu⟩ := TwelveStack.exactly_once X
    refine ⟨p, same_equivalence.trans ((generic_iff _ _).mpr hp) h, ?_⟩
    exact fun q hq ↦ hu q ((generic_iff _ _).mp (same_equivalence.trans hq (same_equivalence.symm h)))
  · rintro ⟨p, hp, _⟩
    exact ⟨entry p, hp⟩

theorem rows_iff (p q : AffineEntry) : Same (fibre (entry p)) (fibre (entry q)) ↔ p = q := by
  rw [generic_iff, ← stackClass_iff]
  exact listedStack_bijective.injective.eq_iff

abbrev Extendible := {Y : GenericPair // Extends Y}

def genericSetoid : Setoid Extendible where
  r X Y := Same X.val Y.val
  iseqv := same_equivalence.comap Subtype.val

abbrev Classes := Quotient genericSetoid

def classOf (Y : Extendible) : Classes := Quotient.mk genericSetoid Y

def listed (p : AffineEntry) : Classes :=
  classOf ⟨fibre (entry p), entry p, same_equivalence.refl _⟩

theorem listed_bijective : Function.Bijective listed := by
  constructor
  · exact fun p q h ↦ (rows_iff p q).mp (Quotient.exact h)
  · intro y
    refine Quotient.inductionOn y ?_
    intro Y
    obtain ⟨p, hp, _⟩ := (extends_iff_unique Y.val).mp Y.property
    exact ⟨p, Quotient.sound hp⟩

def genericClassesEquiv : Classes ≃ AffineClasses :=
  (Equiv.ofBijective listed listed_bijective).symm.trans affineClassesEquiv

theorem twelve_generic : Nat.card Classes = 12 ∧ Function.Bijective listed ∧
    (∀ Y : GenericPair, Extends Y ↔ ∃! p : AffineEntry, Same (fibre (entry p)) Y) ∧
    ∀ Y : RationalAffinePair, Y.Eligible ↔ ∃! p : AffineEntry, Same (fibre (entry p)) (affine Y) :=
  ⟨(Nat.card_congr genericClassesEquiv).trans affineClasses_card, listed_bijective,
    extends_iff_unique, fun Y ↦ (affine_extends_iff Y).symm.trans (extends_iff_unique _)⟩

/-! ## Extension of individual arrows -/

open QuadraticAlgebra

@[ext] theorem GenericIso.ext {P Q : GenericAction} {e d : GenericIso P Q}
    (h : ∀ (A : Type) [CommRing A] [Algebra ℚ A] [Algebra R A] [Compat R ℚ A]
      (x : P.obj A), e.app A x = d.app A x) : e = d := by
  have ha : e.app = d.app := by
    funext A _ _ _ _
    exact Equiv.ext (h A)
  cases e
  cases d
  cases ha
  rfl

variable {P Q : Action}

private theorem map_inj {A C : Type} [CommRing A] [CommRing C] [Algebra R A] [Algebra R C]
    (i : A →ₐ[R] C) (hi : Function.Injective i) : Function.Injective (Q.map i) := by
  intro x y h
  apply Q.diff_inj x
  apply hi
  rw [Q.diff_map, Q.diff_map, h]

/-- A single point over a field detects equality of generic arrows. To compare
with a point over `A`, use their images in `A ⊗[ℚ] K` and simple transitivity. -/
theorem geometric_ext {K : Type} [Field K] [Algebra ℚ K] [Algebra R K] [Compat R ℚ K]
    (e d : GenericIso (restrict P) (restrict Q)) (x : P.obj K)
    (h : e.app K x = d.app K x) : e = d := by
  apply GenericIso.ext
  intro A _ _ _ _ y
  let C := A ⊗[ℚ] K
  let : Algebra R C := Algebra.compHom C (algebraMap R ℚ)
  let : Compat R ℚ C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let l : A →ₐ[ℚ] C := Algebra.TensorProduct.includeLeft
  let r : K →ₐ[ℚ] C := Algebra.TensorProduct.includeRight
  have hl : Function.Injective l := Algebra.TensorProduct.includeLeft_injective
    (algebraMap ℚ K).injective
  apply map_inj (Q := Q) (l.restrictScalars R) hl
  change (restrict Q).map l (e.app A y) = (restrict Q).map l (d.app A y)
  rw [← e.natural, ← d.natural]
  obtain ⟨u, ⟨hu, he⟩, _⟩ := P.principal ((restrict P).map r x) ((restrict P).map l y)
  change (restrict P).act u hu ((restrict P).map r x) = (restrict P).map l y at he
  rw [← he, e.equivariant, d.equivariant, e.natural, d.natural, h]

private abbrev L := AlgebraicClosure ℚ

private theorem frame (F : Torsor) : Nonempty (F.action.obj L) := by
  obtain ⟨a, _, ⟨e⟩⟩ := F.representable
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R L (a : R)) (by decide : 0 < (2 : ℕ))
  refine ⟨(e.app L).symm ?_⟩
  change KummerAlg (a : R) →ₐ[R] L
  exact QuadraticAlgebra.lift ⟨z, by
    rw [← sq, hz, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]⟩

private theorem sign_inj : Function.Injective (algebraMap R L) := by
  have h : Function.Injective (algebraMap R ℚ) := Subtype.val_injective
  exact (algebraMap ℚ L).injective.comp h

/-- An integral automorphism fixing one geometric point is the identity. -/
private theorem fixed (F : Torsor) (e : EquivariantIso F.action F.action) (x : F.action.obj L)
    (h : e.app L x = x) : ∀ (A : Type) [CommRing A] [Algebra R A] (y : F.action.obj A),
      e.app A y = y := by
  obtain ⟨u, rfl, _⟩ := automorphism_unique F e
  have hu : (u : R) = 1 := by
    apply sign_inj
    rw [map_one]
    exact (F.action.diff_act x (algebraMap R L u.val)
      (by rw [← map_pow, u.property, map_one])).symm.trans
        ((congrArg (F.action.diff x) h).trans (F.action.diff_eq x x (one_pow 2) (F.action.one x)))
  intro A _ _ y
  apply F.action.diff_inj y
  exact (F.action.diff_act y (algebraMap R A u.val) (by rw [← map_pow, u.property, map_one])).trans
    ((by rw [hu, map_one] : algebraMap R A u.val = 1).trans
      (F.action.diff_eq y y (one_pow 2) (F.action.one y)).symm)

/-- Full faithfulness, including both signs: each natural equivariant generic
arrow between two integral torsors extends uniquely over the dyadic base. -/
theorem restrictIso_bijective (F G : Torsor) :
    Function.Bijective (restrictIso (P := F.action) (Q := G.action)) := by
  let : Compat R ℚ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨x⟩ := frame F
  constructor
  · intro e d h
    have he : e.app L x = d.app L x := congrArg (fun i ↦ i.app L x) h
    have hf := fixed F (e.trans d.symm) x (by
      change (d.app L).symm (e.app L x) = x
      rw [he, Equiv.symm_apply_apply])
    apply EquivariantIso.ext
    intro A _ _ y
    exact (Equiv.symm_apply_eq (e := d.app A)).mp (hf A y)
  · intro e
    let p : AffineEntry := ⟨(-1, 1), (mem_iff _ _).mpr ⟨Or.inl rfl, Or.inl rfl⟩⟩
    let t := (entry p).1
    obtain ⟨d⟩ := ((generic_iff (t, F) (t, G)).mp ⟨rfl, ⟨e⟩⟩).2
    let w := G.action.diff (d.app L x) (e.app L x)
    have hex : ∃ u : Sign, algebraMap R L u.val = w := by
      rcases sq_eq_one_iff.mp (show w ^ 2 = 1 from G.action.diff_sq _ _) with hw | hw
      · exact ⟨⟨1, one_pow 2⟩, (map_one _).trans hw.symm⟩
      · exact ⟨⟨-1, by simp⟩, by change algebraMap R L (-1) = w; rw [map_neg, map_one, hw]⟩
    obtain ⟨u, hu⟩ := hex
    refine ⟨d.trans (translationIso G.action u), geometric_ext _ _ x ?_⟩
    apply G.action.diff_inj (d.app L x)
    exact (G.action.diff_act (d.app L x) (algebraMap R L u.val)
      (by rw [← map_pow, u.property, map_one])).trans hu

/-! ## The groupoid of extendible generic objects -/

open CategoryTheory

instance genericGroupoid : Groupoid.{1} Extendible where
  Hom X Y := PLift (X.val.1 = Y.val.1) × GenericIso X.val.2 Y.val.2
  id _ := (⟨rfl⟩, GenericIso.refl _)
  comp i j := (⟨i.1.down.trans j.1.down⟩, i.2.trans j.2)
  id_comp _ := Prod.ext (Subsingleton.elim _ _) (GenericIso.ext fun _ _ _ _ _ _ ↦ rfl)
  comp_id _ := Prod.ext (Subsingleton.elim _ _) (GenericIso.ext fun _ _ _ _ _ _ ↦ rfl)
  assoc _ _ _ := Prod.ext (Subsingleton.elim _ _) (GenericIso.ext fun _ _ _ _ _ _ ↦ rfl)
  inv i := (⟨i.1.down.symm⟩, i.2.symm)
  inv_comp i := Prod.ext (Subsingleton.elim _ _)
    (GenericIso.ext fun A _ _ _ _ x ↦ (i.2.app A).apply_symm_apply x)
  comp_inv i := Prod.ext (Subsingleton.elim _ _)
    (GenericIso.ext fun A _ _ _ _ x ↦ (i.2.app A).symm_apply_apply x)

theorem iso_iff (X Y : Extendible) : Nonempty (X ≅ Y) ↔ Same X.val Y.val := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.hom.1.down, ⟨e.hom.2⟩⟩
  · rintro ⟨h, ⟨e⟩⟩
    exact ⟨asIso (show X ⟶ Y from (⟨h⟩, e))⟩

/-- The object and arrow maps are literal restriction to rational algebras. -/
def restriction : Fibre ⥤ Extendible where
  obj X := ⟨fibre (X.1.as, X.2), (X.1.as, X.2), same_equivalence.refl _⟩
  map f := (⟨congrArg genericPoint (Discrete.eq_of_hom f.1)⟩, restrictIso f.2)
  map_id _ := Prod.ext (Subsingleton.elim _ _) (GenericIso.ext fun _ _ _ _ _ _ ↦ rfl)
  map_comp _ _ := Prod.ext (Subsingleton.elim _ _) (GenericIso.ext fun _ _ _ _ _ _ ↦ rfl)

theorem arrow_unique {X Y : Fibre} (f : restriction.obj X ⟶ restriction.obj Y) :
    ∃! g : X ⟶ Y, restriction.map g = f := by
  have h : X.1.as = Y.1.as := genericPoint_injective f.1.down
  obtain ⟨d, hd, hu⟩ := (Function.bijective_iff_existsUnique _).mp
    (restrictIso_bijective X.2 Y.2) f.2
  refine ⟨(eqToHom (congrArg Discrete.mk h), d), Prod.ext (Subsingleton.elim _ _) hd, ?_⟩
  intro g hg
  exact Prod.ext (Subsingleton.elim _ _) (hu g.2 (congrArg Prod.snd hg))

instance restriction_full : restriction.Full where
  map_surjective f := (arrow_unique f).exists

instance restriction_faithful : restriction.Faithful where
  map_injective {_ _} {_ _} h := (arrow_unique _).unique h rfl

instance restriction_essSurj : restriction.EssSurj where
  mem_essImage Y := by
    obtain ⟨X, h⟩ := Y.property
    exact ⟨asObject X, (iso_iff _ _).mpr h⟩

instance restriction_isEquivalence : restriction.IsEquivalence where

def genericEquivalence : Fibre ≌ Extendible := restriction.asEquivalence

def skeletonEquiv : Skeleton Extendible ≃ Classes :=
  Quotient.congrRight (r := isIsomorphicSetoid Extendible) (r' := genericSetoid) iso_iff

/-- The twelve rows are actual objects of the generic groupoid. -/
theorem twelve_skeleton : Nat.card (Skeleton Extendible) = 12 ∧
    Function.Bijective (fun p : AffineEntry ↦ toSkeleton (restriction.obj (asObject (entry p)))) ∧
    ∀ X : Extendible, ∃! p : AffineEntry, Nonempty (restriction.obj (asObject (entry p)) ≅ X) := by
  refine ⟨(Nat.card_congr skeletonEquiv).trans twelve_generic.1,
    skeletonEquiv.symm.bijective.comp listed_bijective, ?_⟩
  exact fun X ↦ (existsUnique_congr fun p ↦ iso_iff (restriction.obj (asObject (entry p))) X).mpr
    ((extends_iff_unique X.val).mp X.property)

/-! ## Recognition on arbitrary affine inputs -/

/-- Evaluation at the two identity points gives inverse algebra maps. This
comparison requires no extension hypothesis on either rational torsor. -/
theorem points_iff {C : Type} [CommRing C] [Algebra ℚ C]
    (U : AffineMuTwoTorsor ℚ B) (V : AffineMuTwoTorsor ℚ C) :
    Nonempty (GenericIso (points V) (points U)) ↔ U.EquivIso V := by
  constructor
  · rintro ⟨e⟩
    let : Algebra R B := Algebra.compHom B (algebraMap R ℚ)
    let : Compat R ℚ B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra R C := Algebra.compHom C (algebraMap R ℚ)
    let : Compat R ℚ C := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let k : B →ₐ[ℚ] C := e.app C (AlgHom.id ℚ C)
    let j : C →ₐ[ℚ] B := e.symm.app B (AlgHom.id ℚ B)
    have hkj : k.comp j = AlgHom.id ℚ C :=
      (e.symm.natural k (AlgHom.id ℚ B)).symm.trans ((e.app C).symm_apply_apply _)
    have hjk : j.comp k = AlgHom.id ℚ B :=
      (e.natural j (AlgHom.id ℚ C)).symm.trans ((e.app B).apply_symm_apply _)
    refine ⟨AlgEquiv.ofAlgHom k j hkj hjk, ?_⟩
    intro T _ _ u hu f
    let : Algebra R T := Algebra.compHom T (algebraMap R ℚ)
    let : Compat R ℚ T := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have h (g : C →ₐ[ℚ] T) : g.comp k = e.app T g := (e.natural g (AlgHom.id ℚ C)).symm
    change (V.act u hu f).comp k = U.act u hu (f.comp k)
    rw [h, h]
    exact e.equivariant u hu f
  · rintro ⟨e, he⟩
    let b (T : Type) [CommRing T] [Algebra ℚ T] : (C →ₐ[ℚ] T) ≃ (B →ₐ[ℚ] T) := {
      toFun := fun f ↦ f.comp e.toAlgHom
      invFun := fun g ↦ g.comp e.symm.toAlgHom
      left_inv := fun f ↦ AlgHom.ext fun x ↦ congrArg f (e.apply_symm_apply x)
      right_inv := fun g ↦ AlgHom.ext fun x ↦ congrArg g (e.symm_apply_apply x) }
    exact ⟨⟨fun A ↦ b A, fun _ _ ↦ rfl, fun u hu f ↦ he _ u hu f⟩⟩

theorem affine_iso_iff (X Y : RationalAffinePair) : Same (affine X) (affine Y) ↔ X.IsIso Y := by
  exact and_congr Iff.rfl ((points_iff Y.torsor X.torsor).trans ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩)

/-- The equivalence on classes sends every rational point functor to its
original class modulo rational equivariant algebra isomorphisms. -/
theorem genericClassesEquiv_affine (Y : EligibleAffinePair) :
    genericClassesEquiv (classOf ⟨affine Y.val, (affine_extends_iff _).mpr Y.property⟩) =
      affineClassOf Y := by
  obtain ⟨p, h, _⟩ := Y.val.eligible_iff.mp Y.property
  have hs := same_equivalence.trans (row_affine p) ((affine_iso_iff _ _).mpr h)
  have hc : classOf ⟨affine Y.val, (affine_extends_iff _).mpr Y.property⟩ = listed p :=
    (Quotient.sound hs).symm
  rw [hc]
  exact (congrArg affineClassesEquiv ((Equiv.ofBijective listed listed_bijective).symm_apply_apply p)).trans
    ((affineClassOf_eq_iff (listedAffinePair p) Y).mpr h)

/-- Precisely two automorphisms survive on every extendible generic object. -/
theorem two_generic_automorphisms (Y : Extendible) : Nat.card (Y ⟶ Y) = 2 := by
  obtain ⟨X, h⟩ := Y.property
  obtain ⟨e⟩ := (iso_iff (restriction.obj (asObject X)) Y).mpr h
  let b : (Y ⟶ Y) ≃ (restriction.obj (asObject X) ⟶ restriction.obj (asObject X)) := {
    toFun := fun f ↦ e.hom ≫ f ≫ e.inv
    invFun := fun g ↦ e.inv ≫ g ≫ e.hom
    left_inv := by intro f; simp
    right_inv := by intro g; simp }
  let c : (asObject X ⟶ asObject X) ≃ (X.2 ⟶ X.2) := {
    toFun := Prod.snd
    invFun := fun g ↦ (𝟙 _, g)
    left_inv := fun _ ↦ Prod.ext (Subsingleton.elim _ _) rfl
    right_inv := fun _ ↦ rfl }
  let d := (Functor.FullyFaithful.ofFullyFaithful restriction).homEquiv (X := asObject X) (Y := asObject X)
  exact (Nat.card_congr ((b.trans d.symm).trans c)).trans (two_automorphisms X.2)

/-- The explicit square-ratio criterion for any two integral presentations.
The equality of parameters is tested in the rational chart. -/
theorem generic_iff_square (X Y : StackPair) {a b : Rˣ}
    (i : EquivariantIso X.2.action (roots a)) (j : EquivariantIso Y.2.action (roots b)) :
    Same (fibre X) (fibre Y) ↔ genericPoint X.1 = genericPoint Y.1 ∧
      IsSquare (((a : R) : ℚ) / ((b : R) : ℚ)) := by
  have ha : IsUnit ((a : R) : ℚ) := a.isUnit.map dyadicRing.val
  have hb : IsUnit ((b : R) : ℚ) := b.isUnit.map dyadicRing.val
  let Z : RationalAffinePair := {
    point := genericPoint Y.1
    A := KummerAlg ((b : R) : ℚ)
    torsor := kummerTorsor hb }
  have h : Same (fibre Y) (affine Z) := (fibre_affine_iff Y Z j).mpr
    ⟨rfl, (kummerTorsor_hasModel_iff hb _).mpr ((kummerIso_iff_unit _ _).mpr ⟨1, by simp⟩)⟩
  have hc : Same (fibre X) (fibre Y) ↔ Same (fibre X) (affine Z) :=
    ⟨fun k ↦ same_equivalence.trans k h, fun k ↦ same_equivalence.trans k (same_equivalence.symm h)⟩
  rw [hc, fibre_affine_iff X Z i]
  exact and_congr Iff.rfl ((kummerTorsor_hasModel_iff hb _).trans
    (kummerIso_iff_isSquare_div _ _ ha.ne_zero hb.ne_zero))

/-- With generic identifications fixed, any two extensions are uniquely
isomorphic by an arrow respecting those identifications. -/
theorem compatible_unique {X Y : Fibre} {Z : Extendible}
    (i : restriction.obj X ≅ Z) (j : restriction.obj Y ≅ Z) :
    ∃! f : X ⟶ Y, restriction.map f ≫ j.hom = i.hom := by
  obtain ⟨g, hg, hu⟩ := arrow_unique (i.hom ≫ j.inv)
  refine ⟨g, by change restriction.map g ≫ j.hom = i.hom; rw [hg]; simp, ?_⟩
  intro f hf
  apply hu
  rw [← hf]
  simp

end Q478.Twelve.TwelveGeneric
