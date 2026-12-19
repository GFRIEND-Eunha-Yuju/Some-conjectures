import TestComponent52Sharp
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # §7: generic isomorphism classes in the two represented stacks

Restriction here is `AtlasComparison.restrictStack`, with its actual essential
image. A choice of extension over the ground ring does not mark an object.
-/
noncomputable section
namespace Q478.TheoremSeven.Seven53
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open Bridge434.Cech Positive.Output.AtlasComparison Positive.Output.AtlasYoneda
open Positive.Output.StackTransport
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Crossing
open Q478.Branch.Surface.Resolution Q478.Branch.Surface.Sections Q478.Cone.QuotientModel
open Q478.Twelve.LegendreProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 600000
set_option synthInstance.maxSize 5600

variable {S X B : Scheme.{0}} (p : X ⟶ S) (b : B ⟶ S)

/-- The actual functor of points over `S`, valued in discrete groupoids. -/
def points : Target S := (yoneda.obj (Over.mk p) ⋙ typeToCat).toPseudofunctor'

instance points_groupoid (T : Over S) : IsGroupoid (Value (points p) T) := by
  change IsGroupoid (Discrete (T ⟶ Over.mk p))
  infer_instance

/-- Étale descent for the represented target, from subcanonicity on the slice. -/
instance points_stack : (points p).IsStack (Scheme.etaleTopology.over S) := by
  let : Scheme.etaleTopology.Subcanonical := .of_le Scheme.etaleTopology_le_proetaleTopology
  let J := Scheme.etaleTopology.over S
  apply Pseudofunctor.IsStack.of_isStackFor
  intro T R hR
  let f := fun i : R.arrows.category ↦ i.obj.hom
  have hf : Sieve.ofArrows _ f ∈ J T := by rw [Sieve.ofArrows_category]; exact hR
  have glue := (Presieve.isSheafFor_arrows_iff (P := yoneda.obj (Over.mk p)) (π := f)).mp
    ((Presieve.isSheafFor_iff_generate _).mpr (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
      (J := J) (yoneda.obj (Over.mk p)) _ hf))
  let L := (points p).toDescentData f
  constructor
  change L.IsEquivalence
  have faithful : L.Faithful := ⟨fun h ↦ Discrete.hom_eq⟩
  have full : L.Full := by
    constructor
    intro M N a
    have eq : M.as = N.as := by
      have h := glue (fun i ↦ f i ≫ M.as) (by
        intro i j Z u v huv
        change u ≫ f i ≫ M.as = v ≫ f j ≫ M.as
        rw [← Category.assoc, huv, Category.assoc])
      exact h.unique (fun _ ↦ rfl) (fun i ↦ (Discrete.eq_of_hom (a.hom i)).symm)
    refine ⟨Discrete.eqToHom eq, ?_⟩
    exact Pseudofunctor.DescentData.hom_ext (fun _ ↦ Discrete.hom_eq)
  have ess : L.EssSurj := by
    constructor
    intro D
    obtain ⟨g,hg,_⟩ := glue (fun i ↦ (D.obj i).as) (fun i j Z u v h ↦
      Discrete.eq_of_hom (D.hom (u ≫ f i) u v rfl h.symm))
    refine ⟨Discrete.mk g, ⟨Pseudofunctor.DescentData.isoMk (fun i ↦ ?_) ?_⟩⟩
    · exact eqToIso (congrArg Discrete.mk (hg i))
    · intros; exact Discrete.hom_eq
  exact { }

/-- Only the generic section is recorded. -/
def extending : Set (B ⟶ X) :=
  {x | x ≫ p = b ∧ ∃ e : S ⟶ X, e ≫ p = 𝟙 _ ∧ b ≫ e = x}

abbrev image := (restrictStack (points p) b).EssImageSubcategory

def fromPoint (x : extending p b) : image p b := by
  refine ⟨Discrete.mk (Over.homMk x.val x.property.1 : Over.mk b ⟶ Over.mk p), ?_⟩
  obtain ⟨e,he,hx⟩ := x.property.2
  let s : root S ⟶ Over.mk p := Over.homMk e he
  have h : baseMap b ≫ s = (Over.homMk x.val x.property.1 : Over.mk b ⟶ Over.mk p) :=
    Over.OverMorphism.ext hx
  exact ⟨Discrete.mk s, ⟨eqToIso (congrArg Discrete.mk h)⟩⟩

theorem classes_injective :
    Function.Injective (fun x : extending p b ↦ toSkeleton (fromPoint p b x)) := by
  intro x y h
  obtain ⟨a⟩ := toSkeleton_eq_toSkeleton_iff.mp h
  exact Subtype.ext (congrArg (fun f : Over.mk b ⟶ Over.mk p ↦ f.left)
    (Discrete.eq_of_hom a.hom.hom))

/-- Every object of the actual essential image comes from an extending
section. An isomorphism over the generic fibre suffices to recover equality. -/
theorem classes_surjective :
    Function.Surjective (fun x : extending p b ↦ toSkeleton (fromPoint p b x)) := by
  intro q
  let M : image p b := (fromSkeleton (image p b)).obj q
  obtain ⟨e,⟨i⟩⟩ := M.property
  have he : baseMap b ≫ e.as = M.obj.as := Discrete.eq_of_hom i.hom
  let x : extending p b := ⟨M.obj.as.left, Over.w M.obj.as, e.as.left, Over.w e.as,
    congrArg (fun f : Over.mk b ⟶ Over.mk p ↦ f.left) he⟩
  refine ⟨x, Eq.trans ?_ (toSkeleton_fromSkeleton_obj q)⟩
  exact congr_toSkeleton_of_iso (ObjectProperty.isoMk _ (Discrete.eqToIso (Over.OverMorphism.ext rfl)))

/-- No extra labels for distinct integral models of the same generic point. -/
def classesEquiv : extending p b ≃ Skeleton (image p b) :=
  Equiv.ofBijective _ ⟨classes_injective p b, classes_surjective p b⟩

/-- The same predicate as the infinitude input of the two lower bounds. -/
def infiniteOn : Prop := Infinite (Skeleton (restrictStack (points p) b).EssImageSubcategory)

theorem infinite_of_sections (h : (extending p b).Infinite) : infiniteOn p b := by
  have : Infinite (extending p b) := h.to_subtype
  exact Infinite.of_injective _ (classes_injective p b)

section Chart
variable [IsSeparated p]

/-- The identity groupoid of the given separated scheme, not a replacement
with the same number of sections. The finite map is its closed diagonal. -/
def identityAtlas : Atlas S where
  U := X
  R := X
  p := p
  s := 𝟙 X
  t := 𝟙 X
  «over» := rfl
  finite := by change IsFinite (pullback.diagonal p); infer_instance
  sourceEtale := by infer_instance
  targetEtale := by infer_instance
  unit := 𝟙 X
  inv := 𝟙 X
  unit_s := Category.comp_id _
  unit_t := Category.comp_id _
  inv_s := Category.comp_id _
  inv_t := Category.comp_id _
  mul := pullback.fst _ _
  mul_s := Category.comp_id _
  mul_t := pullback.condition.trans (Category.comp_id _)

private theorem join_first {T : Scheme.{0}} (a c : T ⟶ (identityAtlas p).R)
    (h : a ≫ (identityAtlas p).t = c ≫ (identityAtlas p).s) :
    (identityAtlas p).join a c h = a := pullback.lift_fst ..

instance identity_laws : GroupoidLaws (identityAtlas p) where
  left a := by rw [join_first]; change (a ≫ 𝟙 _) ≫ 𝟙 _ = a; simp
  right a := join_first ..
  inverse a := by rw [join_first]; change a = (a ≫ 𝟙 _) ≫ 𝟙 _; simp
  inverse' a := by rw [join_first]; change a ≫ 𝟙 _ = (a ≫ 𝟙 _) ≫ 𝟙 _; simp
  assoc a c d h k := by rw [join_first, join_first, join_first]

/-- In the represented fibre an isomorphism is an equality, so both
local lift tests hold, and the composition test is unique. -/
def identityTests : Tests (points p) (identityAtlas p) where
  family := Discrete.mk (𝟙 (Over.mk p))
  arrow := Discrete.eqToIso rfl
  separate := by
    intro Ω _ _ b x y r s _
    apply Subtype.ext
    have h := r.property.1.trans s.property.1.symm
    change r.val ≫ 𝟙 X = s.val ≫ 𝟙 X at h
    exact (cancel_mono (𝟙 X)).mp h
  liftIso := by
    intro T _ x y a
    have e : x ≫ 𝟙 (Over.mk p) = y ≫ 𝟙 (Over.mk p) := Discrete.eq_of_hom a.hom
    have h : x = y := (cancel_mono (𝟙 (Over.mk p))).mp e
    subst y
    refine ⟨T.left.affineCover, fun i ↦ ?_⟩
    let u := leg T (T.left.affineCover.f i)
    exact ⟨⟨(u ≫ x).left, Category.comp_id _, Category.comp_id _⟩, Iso.ext Discrete.hom_eq⟩
  multiply := by intro Ω _ _ u; exact Iso.ext Discrete.hom_eq
  liftObj := by
    intro T _ M t
    refine ⟨T, 𝟙 T, ?_, ⟨t, rfl⟩, M.as, ⟨Discrete.eqToIso ?_⟩⟩
    · change Etale (𝟙 T.left); infer_instance
    · change M.as ≫ 𝟙 (Over.mk p) = 𝟙 T ≫ M.as
      rw [Category.comp_id, Category.id_comp]
/-- Arithmetic part of the lower-bound interface, with the actual atlas and
actual stack fixed by `p` before the infinitude claim. -/
def PresentedInfinite : Prop :=
    GroupoidLaws (identityAtlas p) ∧ IsAffine (identityAtlas p).U ∧
    LocallyOfFiniteType (identityAtlas p).p ∧
    (points p).IsStack (Scheme.etaleTopology.over S) ∧
    (∀ T : Over S, IsGroupoid (Value (points p) T)) ∧
    Nonempty (Tests (points p) (identityAtlas p)) ∧
    Infinite (Skeleton (restrictStack (points p) b).EssImageSubcategory)

theorem presented [IsAffine X] (ft : LocallyOfFiniteType p) (h : infiniteOn p b) :
    PresentedInfinite p b :=
  ⟨identity_laws p, inferInstanceAs (IsAffine X), ft, points_stack p,
   points_groupoid p, ⟨identityTests p⟩, h⟩

end Chart

set_option backward.isDefEq.respectTransparency true

def surfaceProjection : XSpec Ground ⟶ Sp Ground := pX Ground

def coneProjection : Sp QuotientRing ⟶ Sp Ground := Spec.algebraMap Ground QuotientRing

def genericPoint : Sp ℚ ⟶ Sp Ground := Spec.algebraMap Ground ℚ

/-- Both actual rational generic fibres, not just infinitely many integral choices. -/
theorem infinite_classes :
    infiniteOn surfaceProjection genericPoint ∧
    infiniteOn coneProjection genericPoint :=
  ⟨infinite_of_sections surfaceProjection genericPoint infinite_extending_sections.1,
   infinite_of_sections coneProjection genericPoint infinite_extending_sections.2⟩

private theorem ftSpec {A B : Type} [CommRing A] [CommRing B] (u : A →+* B)
    (h : u.FinitePresentation) : LocallyOfFiniteType (Sp.map u) := by
  have : LocallyOfFinitePresentation (Sp.map u) :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)
      (φ := CommRingCat.ofHom u)).mpr h
  infer_instance

instance surfaceSeparated : IsSeparated surfaceProjection := by
  change IsSeparated (Spec.map (CommRingCat.ofHom (constX Ground)))
  infer_instance

instance coneSeparated : IsSeparated coneProjection := by
  change IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap Ground QuotientRing)))
  infer_instance

/-- Unconditional: no hypotheses on étale descent, an atlas or its sections. -/
theorem both_presented :
    PresentedInfinite surfaceProjection genericPoint ∧
    PresentedInfinite coneProjection genericPoint := by
  obtain ⟨hs,ht⟩ := arithmetic_flat_presented
  have : IsAffine (XSpec Ground) := inferInstanceAs (IsAffine (Spec (.of (XRing Ground))))
  exact ⟨presented surfaceProjection genericPoint (ftSpec _ hs.2) infinite_classes.1,
    presented coneProjection genericPoint (ftSpec _ ht.2) infinite_classes.2⟩

end Q478.TheoremSeven.Seven53
end
