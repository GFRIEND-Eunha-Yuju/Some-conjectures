import StackUnits

/-!
# From the given groupoid equations to the essential image

We test the kernel only on geometric stabilizers. Objects of the comparison
category are integral descent data, and arrows are cross-isomorphisms after
base change. No fullness of the restriction functor is built into this model.
-/
open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory Bridge434.Cech
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Positive.Output.AtlasComparison Positive.Output.AtlasYoneda
open Positive.Output.StackTransport
namespace Positive.Output.StackEquations
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S B : Scheme.{0}} {F : Target S} {D : Atlas S}

section Kernel
variable {A : Value F (diagram D).chart}
  (α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A)

/-- Only stabilizers mapping to the identity need to land in the unit locus. -/
def TrivialKernel : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  (b : Spec (.of Ω) ⟶ S) (x : Over.mk b ⟶ (diagram D).chart) (r : (diagram D).Fibre x x),
  evaluate α x x r = Iso.refl _ → Set.range r.val ⊆ Set.range D.unit

variable [GroupoidLaws D] {α}

theorem faithful_iff_kernel (hm : GeometricComposition (D := D) α) :
    GeometricFaithful α ↔ TrivialKernel (D := D) α := by
  have hu := hm.unit_of_idempotent (equations_of_laws D).1
  constructor
  · intro hf Ω _ _ b x r h
    have hr : r = unitAt D x := hf Ω b x x (h.trans (hu.atPoint x).symm)
    rw [hr]
    rintro _ ⟨t, rfl⟩
    exact ⟨x.left t, rfl⟩
  · intro hk Ω _ _ b x y r s h
    let v := reverseAt D s
    have he : joinAt D s v = unitAt D x := by
      apply Subtype.ext
      refine (GroupoidLaws.inverse (D := D) s.val).trans ?_
      rw [← Category.assoc, show s.val ≫ D.s = x.left from s.property.1]
      rfl
    have h₁ : evaluate α x x (joinAt D r v) = Iso.refl _ := by
      rw [hm.atPoint, h, ← hm.atPoint, he, hu.atPoint]
    have h₂ := factor_section D.s D.unit D.unit_s _ (hk Ω b x _ h₁)
    have h₃ : D.divide r.val s.val (r.property.2.trans s.property.2.symm) =
        r.val ≫ D.s ≫ D.unit := by
      refine h₂.trans ?_
      rw [← Category.assoc, show (joinAt D r v).val ≫ D.s = r.val ≫ D.s from
        D.join_s _ _ _, Category.assoc]
    apply Subtype.ext
    refine (divide_join (D := D) r.val s.val (r.property.2.trans s.property.2.symm)).symm.trans ?_
    refine Eq.trans ?_ (GroupoidLaws.left (D := D) s.val)
    apply Datum.join_congr (D := D) _ rfl
    have e : r.val ≫ D.s = s.val ≫ D.s := r.property.1.trans s.property.1.symm
    rw [h₃, ← Category.assoc, e, Category.assoc]
end Kernel

section Arrows
variable {G : Diagram S} {A : Value F G.chart} {T V : Over S}
  (α : (res F G.src).obj A ≅ (res F G.tgt).obj A)

/-- Lift a specified isomorphism near each point of each affine test. No
compatibilities, neighbourhood of fixed size or Zariski splitting required. -/
def EtaleLocalFull : Prop := ∀ {T : Over S}, IsAffine T.left →
  ∀ (x y : T ⟶ G.chart) (a : (res F x).obj A ≅ (res F y).obj A) (t : T.left),
  ∃ (V : Over S) (p : V ⟶ T) (_ : Etale p.left) (_ : t ∈ Set.range p.left)
    (r : G.Fibre (p ≫ x) (p ≫ y)), evaluate α _ _ r = pullIso a p _ _ rfl rfl

variable [F.IsStack (Scheme.etaleTopology.over S)]

/-- Descent of one representative on an étale surjection. Its two restrictions
agree because geometric faithfulness separates codes on the kernel pair. -/
theorem descend_arrow (hf : GeometricFaithful α) (x y : T ⟶ G.chart)
    (a : (res F x).obj A ≅ (res F y).obj A) (p : V ⟶ T) [Etale p.left] [Surjective p.left]
    (r : G.Fibre (p ≫ x) (p ≫ y)) (hr : evaluate α _ _ r = pullIso a p _ _ rfl rfl) :
    ∃ s : G.Fibre x y, evaluate α _ _ s = a := by
  let i := leg V (pullback.fst p.left p.left)
  let j : dom V (pullback.fst p.left p.left) ⟶ V := Over.homMk (pullback.snd p.left p.left)
    (by change _ = pullback.fst p.left p.left ≫ V.hom
        rw [← Over.w p, ← Category.assoc, ← pullback.condition, Category.assoc])
  have h := compatible α (fun _ ↦ faithful α hf) x y a p p r r hr hr i j
    (Over.OverMorphism.ext pullback.condition)
  obtain ⟨g, hg, _⟩ := etale_desc_existsUnique p.left r.val h
  let s : G.Fibre x y := ⟨g, by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hg]; exact r.property.1, by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hg]; exact r.property.2⟩
  refine ⟨s, ?_⟩
  have h' := eval_pre α x y s p _ _ rfl rfl
  rw [show Diagram.pre s p _ _ rfl rfl = r from Subtype.ext hg, hr] at h'
  apply Iso.ext
  apply res_injective p
  rw [map_eq_pullHom _ p _ _ rfl rfl, map_eq_pullHom a.hom p _ _ rfl rfl]
  have hh := congrArg Iso.hom h'.symm
  simp only [pullIso] at hh
  rw [hh]

open Neighbourhoods in
/-- Assemble the neighbourhoods of a single isomorphism. -/
theorem assemble_arrow {I : Type} (Y : I → Over S) (p : ∀ i, Y i ⟶ T)
    (x y : T ⟶ G.chart) (a : (res F x).obj A ≅ (res F y).obj A)
    (r : ∀ i, G.Fibre (p i ≫ x) (p i ≫ y))
    (hr : ∀ i, evaluate α _ _ (r i) = pullIso a (p i) _ _ rfl rfl) :
    ∃ s : G.Fibre (desc Y p ≫ x) (desc Y p ≫ y),
      evaluate α _ _ s = pullIso a (desc Y p) _ _ rfl rfl := by
  let q := desc Y p
  let f := Sigma.desc (fun i ↦ (r i).val)
  have hf (i : I) : (inc Y i).left ≫ f = (r i).val := Sigma.ι_comp_desc _ _
  let s : G.Fibre (q ≫ x) (q ≫ y) := ⟨f, by
    apply Sigma.hom_ext
    intro i
    change (inc Y i).left ≫ f ≫ G.s = (inc Y i).left ≫ q.left ≫ x.left
    rw [← Category.assoc, hf, ← Category.assoc, show (inc Y i).left ≫ q.left = (p i).left from
      congrArg Over.Hom.left (inc_desc Y p i)]
    exact (r i).property.1, by
    apply Sigma.hom_ext
    intro i
    change (inc Y i).left ≫ f ≫ G.t = (inc Y i).left ≫ q.left ≫ y.left
    rw [← Category.assoc, hf, ← Category.assoc, show (inc Y i).left ≫ q.left = (p i).left from
      congrArg Over.Hom.left (inc_desc Y p i)]
    exact (r i).property.2⟩
  have : (F.toDescentData (inc Y)).IsEquivalence := by
    apply F.isEquivalence_toDescentData (J := Scheme.etaleTopology.over S)
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨fun t ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk (fun i ↦ (Y i).left)).surjective t
      exact ⟨i, y, (sigmaMk_mk (fun j ↦ (Y j).left) i y).symm⟩
    · change Etale (Sigma.ι (fun j ↦ (Y j).left) i)
      infer_instance
  refine ⟨s, Iso.ext ?_⟩
  apply (F.toDescentData (inc Y)).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  have hx : inc Y i ≫ q ≫ x = p i ≫ x := by rw [← Category.assoc, inc_desc]
  have hy : inc Y i ≫ q ≫ y = p i ≫ y := by rw [← Category.assoc, inc_desc]
  have hi := eval_pre α _ _ s (inc Y i) _ _ hx hy
  rw [show Diagram.pre s (inc Y i) _ _ hx hy = r i from Subtype.ext (hf i), hr] at hi
  have he : pullIso (evaluate α _ _ s) (inc Y i) _ _ hx hy =
      pullIso (pullIso a q _ _ rfl rfl) (inc Y i) _ _ hx hy := by
    rw [← hi]
    apply Iso.ext
    simp only [pullIso, pullHom_pullHom]
    congr 1
    exact (inc_desc Y p i).symm
  change (res F (inc Y i)).map (evaluate α _ _ s).hom =
    (res F (inc Y i)).map (pullIso a q _ _ rfl rfl).hom
  rw [map_eq_pullHom _ _ _ _ hx hy, map_eq_pullHom (pullIso a q _ _ rfl rfl).hom _ _ _ hx hy]
  have hh := congrArg Iso.hom he
  simp only [pullIso] at hh
  rw [hh]
  rfl

/-- Upgrade étale-local fullness to the previous affine criterion. -/
theorem affineLocalFull (hf : GeometricFaithful α) (hl : EtaleLocalFull α) :
    AffineLocalFull α := by
  intro T hT x y a
  choose Y p he ht r hr using hl hT x y a
  have hc := (CoverFamilies.sigma_iff (fun i ↦ (p i).left)).mpr ⟨he, fun t ↦ ⟨t, ht t⟩⟩
  let q := Neighbourhoods.desc Y p
  have : Etale q.left := hc.1
  have : Surjective q.left := hc.2
  obtain ⟨s, hs⟩ := assemble_arrow α Y p x y a r hr
  obtain ⟨v, rfl⟩ := descend_arrow α hf x y a q s hs
  exact ⟨T.left.affineCover, fun i ↦ ⟨_, eval_pre α x y v _ _ _ rfl rfl⟩⟩
end Arrows

section Image
open Descent
variable (D : Atlas S) [GroupoidLaws D] (b : B ⟶ S)

/-- Retain actual integral charts but allow all arrows between their fibres. -/
abbrev Equations := InducedCategory (Descent (D.baseChange b))
  (fun P : Descent D ↦ P.pull b)

/-- The morphisms are precisely the original cross-isomorphisms on the fibre. -/
def crossEquiv (P Q : Equations D b) : (P ⟶ Q) ≃
    CrossIso ((show Descent D from P).pull b).datum ((show Descent D from Q).pull b).datum :=
  InducedCategory.homEquiv

abbrev equationsFunctor : Equations D b ⥤ (restrictionFunctor (D := D) b).EssImageSubcategory :=
  (restrictionFunctor (D := D) b).essImage.lift
    (inducedFunctor (fun P : Descent D ↦ P.pull b)) (fun P ↦ ⟨P, ⟨Iso.refl _⟩⟩)

instance equations_full : (equationsFunctor D b).Full := by
  unfold equationsFunctor
  infer_instance
instance equations_faithful : (equationsFunctor D b).Faithful := by
  unfold equationsFunctor
  infer_instance
instance equations_essSurj : (equationsFunctor D b).EssSurj where
  mem_essImage Y := by
    obtain ⟨P, ⟨e⟩⟩ := Y.property
    exact ⟨P, ⟨(restrictionFunctor (D := D) b).essImage.isoMk e⟩⟩
instance equations_isEquivalence : (equationsFunctor D b).IsEquivalence where

/-- Send an actual integral cross-isomorphism to its base change. -/
def integral : Descent D ⥤ Equations D b where
  obj P := P
  map a := InducedCategory.homMk ((restrictionFunctor (D := D) b).map a)
  map_id P := InducedCategory.hom_ext ((restrictionFunctor (D := D) b).map_id P)
  map_comp a c := InducedCategory.hom_ext ((restrictionFunctor (D := D) b).map_comp a c)

/-- Two integral data are identified precisely by an arrow on the fibre. -/
def crossSetoid : Setoid (Descent D) :=
  Setoid.comap (fun P : Descent D ↦ P.pull b) (isoSetoid (D.baseChange b))

theorem quotient_eq_iff (P Q : Descent D) :
    Quotient.mk (crossSetoid D b) P = Quotient.mk (crossSetoid D b) Q ↔
      Nonempty (CrossIso (P.pull b).datum (Q.pull b).datum) :=
  ⟨Quotient.exact, fun h ↦ by apply Quotient.sound; exact h⟩

def quotientEquiv : Quotient (crossSetoid D b) ≃ Skeleton (Equations D b) :=
  Quotient.congrRight (r := crossSetoid D b) (r' := isIsomorphicSetoid (Equations D b))
    (fun P Q ↦ by
      constructor
      · rintro ⟨a⟩
        exact ⟨InducedCategory.isoMk (crossIsoEquivIso (P.pull b) (Q.pull b) a)⟩
      · rintro ⟨e⟩
        exact ⟨(crossEquiv D b P Q) e.hom⟩)

variable {D} [F.IsStack (Scheme.etaleTopology.over S)] (M : Presentation F D)

/-- The full essential image of the given stack, including all automorphisms. -/
def imageEquiv : Equations D b ≌ (restrictStack F b).EssImageSubcategory :=
  (equationsFunctor D b).asEquivalence.trans (imageEquivalence M b).symm

/-- On every arrow of the model, applying the fibre comparison recovers the
original cross-isomorphism up to this single natural change of presentation. -/
def fibreComparison : (imageEquiv b M).functor ⋙ (restrictStack F b).essImage.ι ⋙
    overFibre M b ≅ inducedFunctor (fun P : Descent D ↦ P.pull b) :=
  Functor.isoWhiskerRight (Functor.isoWhiskerLeft (equationsFunctor D b) (imageEquivalence M b).counitIso)
    (restrictionFunctor (D := D) b).essImage.ι

/-- Factoring through the groupoid of equations gives the original restriction
functor, naturally on the entire value category over the base. -/
def realizeRestriction : overBase M ⋙ integral D b ⋙ (imageEquiv b M).functor ⋙
    (restrictStack F b).essImage.ι ≅ restrictStack F b :=
  ((Functor.whiskeringRight _ _ _).obj (overFibre M b)).preimageIso
    (Functor.isoWhiskerLeft (overBase M ⋙ integral D b) (fibreComparison b M) ≪≫
      (restrictionIso M b).symm)

/-- The precise quotient on objects, with no extension of arrows required. -/
def quotientImageEquiv : Quotient (crossSetoid D b) ≃
    Skeleton (restrictStack F b).EssImageSubcategory :=
  let H := (imageEquiv b M).functor
  (quotientEquiv D b).trans (Equiv.ofBijective H.mapSkeleton.obj
    ⟨H.mapSkeleton_injective, H.mapSkeleton_surjective⟩)

@[simp] theorem quotientImageEquiv_mk (P : Descent D) :
    quotientImageEquiv b M (Quotient.mk (crossSetoid D b) P) =
      toSkeleton ((imageEquiv b M).functor.obj P) :=
  Functor.mapSkeleton_obj_toSkeleton (imageEquiv b M).functor (show Equations D b from P)

/-- For a given chart of `Y`, the witnesses themselves are identified, including
all their automorphism choices. -/
def witnessEquiv (P : Descent D) {Y : Value F (Over.mk b)}
    (L : Local M (Projection.fibre D b) Y) :
    (((imageEquiv b M).functor.obj P).obj ≅ Y) ≃ CrossIso (P.pull b).datum L.datum := by
  let Z := ((imageEquiv b M).functor.obj P).obj
  let i : (overFibre M b).obj Z ≅ P.pull b := (fibreComparison b M).app P
  let j : (overFibre M b).obj Y ≅ L.obj := compareIso M (Projection.fibre D b) L
  refine (Functor.FullyFaithful.ofFullyFaithful (overFibre M b)).isoEquiv.trans
    (Equiv.trans ?_ (crossIsoEquivIso (P.pull b) L.obj).symm)
  exact { toFun := fun f ↦ i.symm ≪≫ f ≪≫ j
          invFun := fun g ↦ i ≪≫ g ≪≫ j.symm
          left_inv := fun f ↦ by ext; simp
          right_inv := fun g ↦ by ext; simp }

/-- Both the integral and the fibre lift can be prescribed. An isomorphism
on the fibre need not have any integral representative. -/
def restrictionWitnessEquiv {X : Value F (root S)} {Y : Value F (Over.mk b)}
    (K : Local M (Projection.original D) X) (L : Local M (Projection.fibre D b) Y) :
    ((restrictStack F b).obj X ≅ Y) ≃ CrossIso (K.obj.pull b).datum L.datum := by
  let H := integral D b ⋙ (imageEquiv b M).functor ⋙ (restrictStack F b).essImage.ι
  let i : H.obj K.obj ≅ (restrictStack F b).obj X :=
    H.mapIso (compareIso M (Projection.original D) K).symm ≪≫ (realizeRestriction b M).app X
  refine Equiv.trans ?_ (witnessEquiv b M K.obj L)
  exact { toFun := fun f ↦ i ≪≫ f
          invFun := fun g ↦ i.symm ≪≫ g
          left_inv := fun f ↦ by ext; simp
          right_inv := fun g ↦ by ext; simp }

/-- Membership of a specific class of the original stack is witnessed by an
actual cross-isomorphism out of the prescribed datum. -/
theorem quotientImageEquiv_iff_cross (P : Descent D)
    (Y : (restrictStack F b).EssImageSubcategory) (L : Local M (Projection.fibre D b) Y.obj) :
    quotientImageEquiv b M (Quotient.mk (crossSetoid D b) P) = toSkeleton Y ↔
      Nonempty (CrossIso (P.pull b).datum L.datum) := by
  rw [quotientImageEquiv_mk, toSkeleton_eq_toSkeleton_iff,
    ← (witnessEquiv b M P L).nonempty_congr]
  exact (Functor.FullyFaithful.ofFullyFaithful (restrictStack F b).essImage.ι).isoEquiv.nonempty_congr

/-- Any chosen local chart on the fibre may be used to check extendability. -/
theorem essImage_iff_cross {Y : Value F (Over.mk b)} (L : Local M (Projection.fibre D b) Y) :
    (restrictStack F b).essImage Y ↔
      ∃ P : Descent D, Nonempty (CrossIso (P.pull b).datum L.datum) := by
  rw [essImage_iff M b Y]
  let i := compareIso M (Projection.fibre D b) L
  constructor
  · rintro ⟨P, ⟨e⟩⟩
    exact ⟨P, ⟨(e ≪≫ i).hom⟩⟩
  · rintro ⟨P, ⟨a⟩⟩
    exact ⟨P, ⟨asIso (show P.pull b ⟶ L.obj from a) ≪≫ i.symm⟩⟩

/-- Uniqueness holds after taking the fibre cross-isomorphism quotient. -/
theorem essImage_iff_unique_class {Y : Value F (Over.mk b)} (L : Local M (Projection.fibre D b) Y) :
    (restrictStack F b).essImage Y ↔ ∃! c : Quotient (crossSetoid D b),
      ∃ P : Descent D, Quotient.mk (crossSetoid D b) P = c ∧
        Nonempty (CrossIso (P.pull b).datum L.datum) := by
  rw [essImage_iff_cross b M L]
  constructor
  · rintro ⟨P, ⟨a⟩⟩
    refine ⟨Quotient.mk (crossSetoid D b) P, ⟨P, rfl, ⟨a⟩⟩, ?_⟩
    rintro c ⟨Q, hQ, ⟨d⟩⟩
    exact hQ.symm.trans ((quotient_eq_iff D b Q P).mpr ⟨d.trans a.symm⟩)
  · rintro ⟨_, ⟨P, _, h⟩, _⟩
    exact ⟨P, h⟩
end Image

section Input
variable [GroupoidLaws D] [F.IsStack (Scheme.etaleTopology.over S)]
  {A : Value F (diagram D).chart}
  (α : (res F (diagram D).src).obj A ≅ (res F (diagram D).tgt).obj A)
  (hm : GeometricComposition (D := D) α) (hk : TrivialKernel (D := D) α)
  (hr : EtaleLocalFull α) (ho : AffineLifts (G := diagram D) A)

/-- Reconstruct the tests on the supplied atlas from the stabilizer kernel and
pointwise étale neighbourhoods of objects and isomorphisms. -/
def tests : Tests F D where
  family := A
  arrow := α
  separate := (faithful_iff_kernel hm).mpr hk
  liftIso := affineLocalFull α ((faithful_iff_kernel hm).mpr hk) hr
  multiply := hm
  liftObj := ho

variable [∀ W : Over S, IsGroupoid (Value F W)] (b : B ⟶ S)

/-- The groupoid model of the essential image for the given atlas equations. -/
def localImageEquiv : Equations D b ≌ (restrictStack F b).EssImageSubcategory :=
  imageEquiv b (tests α hm hk hr ho).present

/-- Specialization to an already supplied representing arrow scheme. -/
def representedImageEquiv (Q : Representation F (diagram D))
    (h : GeometricComposition (D := D) Q.univ) (hc : AffineLifts (G := diagram D) Q.A) :
    Equations D b ≌ (restrictStack F b).EssImageSubcategory :=
  imageEquiv b (Q.ofPointwise (cocycle Q h) (pointwise Q hc))
end Input


end
end Positive.Output.StackEquations
