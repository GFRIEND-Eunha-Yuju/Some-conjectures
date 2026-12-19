import AtlasYoneda
import StackEnumeration

/-!
# Affine tests for the presentation in §§3 and 5

The test scheme and the double intersections of its affine cover need not
be affine. First separate arrows by affine tests, then use that result on
the double intersections to glue representatives. Stack separatedness is
used only to compare the resulting isomorphism with the one prescribed.
-/
open AlgebraicGeometry CategoryTheory Limits Opposite Bicategory Bridge434.Cech
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open Positive.Output.AtlasComparison Positive.Output.AtlasYoneda
namespace Positive.Output.StackTransport
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {S : Scheme.{0}} {F : Target S} {G : Diagram S} {W Z : Over S}
  {A : Value F G.chart} (e : (res F G.src).obj A ≅ (res F G.tgt).obj A)

/-- Restriction before any representability result is available. -/
theorem eval_pre (x y : W ⟶ G.chart) (r : G.Fibre x y)
    (j : Z ⟶ W) (x' y' : Z ⟶ G.chart) (hx : j ≫ x = x') (hy : j ≫ y = y') :
    evaluate e x' y' (Diagram.pre r j x' y' hx hy) =
      pullIso (evaluate e x y r) j x' y' hx hy := by
  apply Iso.ext
  simp only [evaluate, pullIso, pullHom_pullHom]
  rfl

def AffineFaithful : Prop := ∀ {T : Over S}, IsAffine T.left →
  ∀ x y : T ⟶ G.chart, Function.Injective (evaluate e x y)

theorem injective (h : AffineFaithful e) (x y : W ⟶ G.chart) :
    Function.Injective (evaluate e x y) := by
  intro r s hrs
  apply Subtype.ext
  apply W.left.affineCover.hom_ext
  intro i
  let j := leg W (W.left.affineCover.f i)
  have hi := h (T := dom W (W.left.affineCover.f i))
    (Scheme.isAffine_affineCover W.left i) (j ≫ x) (j ≫ y)
  exact congrArg Subtype.val (hi (a₁ := Diagram.pre r j _ _ rfl rfl)
    (a₂ := Diagram.pre s j _ _ rfl rfl) (by rw [eval_pre, eval_pre, hrs]))

/-- Two codes for restrictions of the same isomorphism agree on every
common refinement, including nonaffine ones. -/
theorem compatible (h : AffineFaithful e) (x y : W ⟶ G.chart)
    (a : (res F x).obj A ≅ (res F y).obj A)
    {U V : Over S} (p : U ⟶ W) (q : V ⟶ W)
    (r : G.Fibre (p ≫ x) (p ≫ y)) (s : G.Fibre (q ≫ x) (q ≫ y))
    (hr : evaluate e _ _ r = pullIso a p _ _ rfl rfl)
    (hs : evaluate e _ _ s = pullIso a q _ _ rfl rfl)
    (i : Z ⟶ U) (j : Z ⟶ V) (w : i ≫ p = j ≫ q) : i.left ≫ r.val = j.left ≫ s.val := by
  let t := i ≫ p
  let r' := Diagram.pre r i (t ≫ x) (t ≫ y) (Category.assoc ..).symm (Category.assoc ..).symm
  let s' := Diagram.pre s j (t ≫ x) (t ≫ y) (by rw [← Category.assoc, ← w])
    (by rw [← Category.assoc, ← w])
  suffices r' = s' from congrArg Subtype.val this
  apply injective e h
  dsimp only [r', s']
  rw [eval_pre, eval_pre, hr, hs]
  apply Iso.ext
  simp only [pullIso, pullHom_pullHom]
  congr 1

variable [F.IsStack (Scheme.etaleTopology.over S)]

/-- Local equality of isomorphisms can be detected with the very same cover. -/
theorem iso_ext (x y : W ⟶ G.chart) (a b : (res F x).obj A ≅ (res F y).obj A)
    (C : W.left.OpenCover) (h : ∀ i, let p := leg W (C.f i)
      pullIso a p _ _ rfl rfl = pullIso b p _ _ rfl rfl) : a = b := by
  let p := fun i ↦ leg W (C.f i)
  have : (F.toDescentData p).IsEquivalence := by
    apply F.isEquivalence_toDescentData (J := Scheme.etaleTopology.over S)
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    apply Precoverage.generate_mem_toGrothendieck
    rw [Scheme.ofArrows_mem_precoverage_iff]
    exact ⟨fun t ↦ ⟨C.idx t, C.covers t⟩, fun i ↦ show Etale (C.f i) by infer_instance⟩
  apply Iso.ext
  apply (F.toDescentData p).map_injective
  apply Pseudofunctor.DescentData.hom_ext
  intro i
  change (res F (p i)).map a.hom = (res F (p i)).map b.hom
  have hi : pullHom a.hom (p i) _ _ rfl rfl = pullHom b.hom (p i) _ _ rfl rfl :=
    congrArg Iso.hom (h i)
  rw [map_eq_pullHom a.hom (p i) _ _ rfl rfl, map_eq_pullHom b.hom (p i) _ _ rfl rfl, hi]

/-- The cover may depend on the isomorphism. No overlap data are inputs. -/
theorem glue (h : AffineFaithful e) (x y : W ⟶ G.chart)
    (a : (res F x).obj A ≅ (res F y).obj A) (C : W.left.OpenCover)
    (hl : ∀ i, let p := leg W (C.f i)
      ∃ r : G.Fibre (p ≫ x) (p ≫ y), evaluate e _ _ r = pullIso a p _ _ rfl rfl) :
    ∃ r : G.Fibre x y, evaluate e x y r = a := by
  let p := fun i ↦ leg W (C.f i)
  choose r hr using hl
  let f := fun i ↦ (r i).val
  have hf : ∀ i j, pullback.fst (C.f i) (C.f j) ≫ f i = pullback.snd _ _ ≫ f j := by
    intro i j
    let u := leg (dom W (C.f i)) (pullback.fst (C.f i) (C.f j))
    let v := liftLeg (p := C.f j) (u ≫ p i) (pullback.snd (C.f i) (C.f j))
      pullback.condition.symm
    exact compatible e h x y a (p i) (p j) (r i) (r j) (hr i) (hr j) u v
      (Over.OverMorphism.ext pullback.condition)
  let b : G.Fibre x y := ⟨C.glueMorphisms f hf, by
    apply C.hom_ext
    intro i
    rw [C.ι_glueMorphisms_assoc]
    exact (r i).property.1, by
    apply C.hom_ext
    intro i
    rw [C.ι_glueMorphisms_assoc]
    exact (r i).property.2⟩
  refine ⟨b, iso_ext x y _ _ C ?_⟩
  intro i
  have hb : Diagram.pre b (p i) _ _ rfl rfl = r i :=
    Subtype.ext (C.ι_glueMorphisms f hf i)
  exact (eval_pre e x y b (p i) _ _ rfl rfl).symm.trans
    ((congrArg (evaluate e _ _) hb).trans (hr i))

/-- On affine tests, the representative need only exist Zariski locally. -/
def AffineLocalFull : Prop := ∀ {T : Over S}, IsAffine T.left →
  ∀ (x y : T ⟶ G.chart) (a : (res F x).obj A ≅ (res F y).obj A),
  ∃ C : T.left.OpenCover.{0}, ∀ i, let p := leg T (C.f i)
    ∃ r : G.Fibre (p ≫ x) (p ≫ y), evaluate e _ _ r = pullIso a p _ _ rfl rfl

/-- A genuinely global isomorphism classifier from affine and local tests. -/
theorem bijective (h : AffineFaithful e) (k : AffineLocalFull e) (x y : W ⟶ G.chart) :
    Function.Bijective (evaluate e x y) := by
  refine ⟨injective e h x y, fun a ↦ glue e h x y a W.left.affineCover ?_⟩
  intro i
  let p := leg W (W.left.affineCover.f i)
  obtain ⟨C, hC⟩ := k (T := dom W (W.left.affineCover.f i))
    (Scheme.isAffine_affineCover W.left i) (p ≫ x) (p ≫ y) (pullIso a p _ _ rfl rfl)
  exact glue e h (p ≫ x) (p ≫ y) (pullIso a p _ _ rfl rfl) C hC

/-- Ordinary bijectivity on affine schemes is a sufficient special case. -/
theorem of_affine (h : ∀ {T : Over S}, IsAffine T.left →
    ∀ x y : T ⟶ G.chart, Function.Bijective (evaluate e x y)) (x y : W ⟶ G.chart) :
    Function.Bijective (evaluate e x y) := by
  apply bijective e (fun ht x y ↦ (h ht x y).1)
  intro T ht u v a
  obtain ⟨r, rfl⟩ := (h ht u v).2 a
  exact ⟨T.left.affineCover, fun i ↦ ⟨_, eval_pre e u v r _ _ _ rfl rfl⟩⟩

def representation (h : AffineFaithful e) (k : AffineLocalFull e) : Representation F G :=
  ⟨A, e, bijective e h k⟩

/-- The atlas need only lift objects on affine test schemes point by point. -/
def AffineLifts (A : Value F G.chart) : Prop := ∀ {T : Over S}, IsAffine T.left →
  ∀ (X : Value F T) (t : T.left),
  ∃ (V : Over S) (p : V ⟶ T) (_ : Etale p.left) (_ : t ∈ Set.range p.left)
    (x : V ⟶ G.chart), Nonempty ((res F x).obj A ≅ (res F p).obj X)

omit [F.IsStack (Scheme.etaleTopology.over S)] in
theorem pointwise (P : Representation F G) (h : AffineLifts (G := G) P.A) : P.Pointwise := by
  intro T X t
  let i := T.left.affineCover.idx t
  let p := leg T (T.left.affineCover.f i)
  obtain ⟨u, hu⟩ := T.left.affineCover.covers t
  obtain ⟨V, q, hq, ⟨v, hv⟩, x, ⟨a⟩⟩ := h (T := dom T (T.left.affineCover.f i))
    (Scheme.isAffine_affineCover T.left i) ((res F p).obj X) u
  refine ⟨V, q ≫ p, ?_, ⟨v, ?_⟩, x, ⟨a ≪≫ (iter p q X).symm⟩⟩
  · change Etale (q.left ≫ T.left.affineCover.f i)
    infer_instance
  · change (T.left.affineCover.f i) (q.left v) = t
    rw [hv]
    exact hu

section Geometric
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 45000
omit [F.IsStack (Scheme.etaleTopology.over S)]

/-- The open diagonal detects equality even on nonreduced test schemes. -/
theorem etale_ext {X Y B : Scheme.{0}} (f : Y ⟶ B) [Etale f]
    (r s : X ⟶ Y) (w : r ≫ f = s ≫ f)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ X), u ≫ r = u ≫ s) :
    r = s := by
  let d := pullback.diagonal f
  let a := pullback.lift r s w
  have hd : Set.range a ⊆ Set.range d := by
    rintro _ ⟨x, rfl⟩
    let Ω := AlgebraicClosure (X.residueField x)
    let u : Spec (.of Ω) ⟶ X := Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) ≫
      X.fromSpecResidueField x
    have hu : u default = x := Scheme.fromSpecResidueField_apply x (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) Ω)) default)
    have he : (u ≫ r) ≫ d = u ≫ a := by
      apply pullback.hom_ext
      · simp [d, a]
      · simpa [d, a] using h Ω u
    refine ⟨(u ≫ r) default, ?_⟩
    rw [← Scheme.Hom.comp_apply, he, Scheme.Hom.comp_apply, hu]
  have : IsOpenImmersion d := FormallyUnramified.isOpenImmersion_diagonal f
  have hf := IsOpenImmersion.lift_fac d a hd
  have h₁ := congrArg (fun t ↦ t ≫ pullback.fst f f) hf
  have h₂ := congrArg (fun t ↦ t ≫ pullback.snd f f) hf
  simp only [d, a, Category.assoc, pullback.diagonal_fst, pullback.diagonal_snd,
    Category.comp_id, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  exact h₁.symm.trans h₂

/-- Only geometric points, with both endpoints prescribed. -/
def GeometricFaithful : Prop := ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  (b : Spec (.of Ω) ⟶ S) (x y : Over.mk b ⟶ G.chart), Function.Injective (evaluate e x y)

theorem faithful (h : GeometricFaithful e) (x y : W ⟶ G.chart) :
    Function.Injective (evaluate e x y) := by
  intro r s hrs
  have := G.sourceEtale
  apply Subtype.ext
  apply etale_ext G.s _ _ (r.property.1.trans s.property.1.symm)
  intro Ω _ _ u
  let j := leg W u
  have hi := h Ω (u ≫ W.hom) (j ≫ x) (j ≫ y)
  exact congrArg Subtype.val (hi (a₁ := Diagram.pre r j _ _ rfl rfl)
    (a₂ := Diagram.pre s j _ _ rfl rfl) (by rw [eval_pre, eval_pre, hrs]))

/-- Equality in the target can now also be tested on geometric points,
when the two objects are pulled back from the chart. -/
theorem iso_geometric_ext (P : Representation F G) (x y : W ⟶ G.chart)
    (a b : (res F x).obj P.A ≅ (res F y).obj P.A)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ W.left),
      pullIso a (leg W u) _ _ rfl rfl = pullIso b (leg W u) _ _ rfl rfl) : a = b := by
  have := G.sourceEtale
  apply (P.classify x y).injective
  apply Subtype.ext
  apply etale_ext G.s _ _ ((P.classify x y a).property.1.trans (P.classify x y b).property.1.symm)
  intro Ω _ _ u
  change (leg W u).left ≫ (P.classify x y a).val = (leg W u).left ≫ (P.classify x y b).val
  rw [← P.classify_pre x y a (leg W u) _ _ rfl rfl, ← P.classify_pre x y b (leg W u) _ _ rfl rfl,
    h Ω u]
end Geometric

section Original
variable {D : Atlas S}

/-- Test the supplied multiplication on geometric composable pairs, using
only the original diagram, family, and isomorphism on the arrow scheme. -/
def GeometricComposition {B : Value F (diagram D).chart}
    (α : (res F (diagram D).src).obj B ≅ (res F (diagram D).tgt).obj B) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (u : Spec (.of Ω) ⟶ (diagram D).pairs.left),
    let j := leg (diagram D).pairs u
    let m : (diagram D).Fibre (diagram D).start (diagram D).finish := ⟨D.mul, D.mul_s, D.mul_t⟩
    evaluate α _ _ (Diagram.pre m j _ _ rfl rfl) =
      evaluate α _ _ (Diagram.pre (diagram D).lhs j _ _ rfl rfl) ≪≫
      evaluate α _ _ (Diagram.pre (diagram D).rhs j _ _ rfl rfl)

omit [F.IsStack (Scheme.etaleTopology.over S)] in
theorem cocycle (P : Representation F (diagram D))
    (h : GeometricComposition (D := D) P.univ) : P.Cocycle := by
  apply iso_geometric_ext P
  intro Ω _ _ u
  have hu := h Ω u
  dsimp only at hu
  rw [eval_pre, eval_pre, eval_pre] at hu
  refine hu.trans ?_
  apply Iso.ext
  exact (pull_comp _ _ _ _ _ _ rfl rfl rfl).symm

/-- Input tests, with no global classifier or global cocycle supplied. -/
structure Tests (F : Target S) (D : Atlas S) where
  family : Value F (diagram D).chart
  arrow : (res F (diagram D).src).obj family ≅ (res F (diagram D).tgt).obj family
  separate : GeometricFaithful arrow
  liftIso : AffineLocalFull arrow
  multiply : GeometricComposition (D := D) arrow
  liftObj : AffineLifts (G := diagram D) family

namespace Tests
variable (t : Tests F D)

def yoneda : Representation F (diagram D) :=
  representation t.arrow (fun _ ↦ faithful t.arrow t.separate) t.liftIso

theorem coherent : t.yoneda.Cocycle := cocycle t.yoneda t.multiply

theorem lifts : t.yoneda.Pointwise := pointwise t.yoneda t.liftObj

variable [GroupoidLaws D]

theorem recover : t.yoneda.atlas = D := t.yoneda.atlas_eq t.coherent

variable [∀ W : Over S, IsGroupoid (Value F W)]

/-- A presentation for the fixed input equations, not just an isomorphic atlas. -/
def present : Presentation F D := t.yoneda.ofPointwise t.coherent t.lifts

theorem eligible {B : Scheme.{0}} (b : B ⟶ S) (Y : Value F (Over.mk b)) :
    ((overFibre t.present b).obj Y).cls ∈ Descent.eligible D b ↔ (restrictStack F b).essImage Y :=
  eligible_iff t.present b Y
end Tests
end Original

section Enumeration
open NumberField ZeroJoin Descent
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
universe u v
variable {K : IntermediateField ℚ ℂ} {s : List (𝓞 K)}
  {D : Atlas (placeOpen K s).toScheme} [GroupoidLaws D]
  {b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme}
  {m : ℕ} {L : Fin m → Batch D}

/-- The certified arithmetic rows are unchanged. The tests are used only for
interpreting them as isomorphism classes of the target stack. -/
theorem table (h : CategoricalRows b L) (H : Target.{v,u} (placeOpen K s).toScheme)
    [H.IsStack (Scheme.etaleTopology.over (placeOpen K s).toScheme)]
    [∀ W : Over (placeOpen K s).toScheme, IsGroupoid (Value H W)] (t : Tests H D) :
    (∀ Y : Value H (Over.mk b), (restrictStack H b).essImage Y ↔
      ∃! r : Row L, Occurs b L ((overFibre t.present b).obj Y) r) ∧
    (∀ Y Z : Value H (Over.mk b), ∀ r q : Row L,
      Occurs b L ((overFibre t.present b).obj Y) r → Occurs b L ((overFibre t.present b).obj Z) q →
        (r = q ↔ Nonempty (Y ≅ Z))) ∧
    (∃ f : Skeleton (restrictStack H b).EssImageSubcategory ≃ Row L,
      ∀ Y r, f (toSkeleton Y) = r ↔ Occurs b L ((overFibre t.present b).obj Y.obj) r) ∧
    Finite (Skeleton (Value H (root (placeOpen K s).toScheme))) ∧
    Finite (Skeleton (restrictStack H b).EssImageSubcategory) ∧
    Nat.card (Skeleton (Value H (root (placeOpen K s).toScheme))) = ∑ i, (L i).t ∧
    Nat.card (Skeleton (restrictStack H b).EssImageSubcategory) = ∑ i, (L i).t :=
  h.stack_table H t.present
end Enumeration
end
end Positive.Output.StackTransport

namespace Positive.Output.StackTransport
noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {S : Scheme.{0}} {F : Target S} {D : Atlas S}
  (Q : Representation F (diagram D)) (h : Q.Cocycle)

/-- Two one-sided checks on the input equations suffice. In particular,
associativity is not required as an input. -/
def LeftUnit (D : Atlas S) : Prop := ∀ {T : Scheme.{0}} (a : T ⟶ D.R),
  D.join (a ≫ D.s ≫ D.unit) a (by simp) = a

def RightInverse (D : Atlas S) : Prop := ∀ {T : Scheme.{0}} (a : T ⟶ D.R),
  D.join a (a ≫ D.inv) (by simp) = a ≫ D.s ≫ D.unit

-- Mixed unit and inverse uniqueness as in AtlasYoneda, applied in Q.atlas.
include h in
private theorem unit_of_left (left : LeftUnit D) : Q.unit = D.unit := by
  have hs : Q.unit ≫ D.s = 𝟙 _ := Q.atlas.unit_s
  have ht : D.unit ≫ Q.atlas.t = 𝟙 _ := D.unit_t
  refine (left Q.unit).symm.trans ?_
  refine Eq.trans ?_ (GroupoidLaws.right (D := Q.atlas) D.unit)
  refine Eq.trans ?_ (Q.join_input h D.unit (D.unit ≫ Q.atlas.t ≫ Q.atlas.unit) (by
    change _ = (D.unit ≫ Q.atlas.t ≫ Q.atlas.unit) ≫ Q.atlas.s
    rw [Category.assoc, Category.assoc, Q.atlas.unit_s, Category.comp_id]; rfl)).symm
  apply Datum.join_congr (D := D)
  · rw [← Category.assoc, hs, Category.id_comp]
  · rw [← Category.assoc, ht, Category.id_comp]; rfl

section
variable [GroupoidLaws D]
private theorem inverse_unique {B : Scheme.{0}} (r s : B ⟶ D.R) (e : r ≫ D.t = s ≫ D.s)
    (h : D.join r s e = r ≫ D.s ≫ D.unit) : s = r ≫ D.inv := by
  refine (GroupoidLaws.left (D := D) s).symm.trans ?_
  refine Eq.trans ?_ ((GroupoidLaws.assoc (D := D) (r ≫ D.inv) r s (by simp) e).trans ?_)
  · apply Datum.join_congr (D := D) _ rfl
    rw [GroupoidLaws.inverse', ← Category.assoc, ← e, Category.assoc]
  · refine Eq.trans ?_ (GroupoidLaws.right (D := D) (r ≫ D.inv))
    apply Datum.join_congr (D := D) rfl
    rw [h, Category.assoc, D.inv_t_assoc]

end

include h in
private theorem inv_of_right (left : LeftUnit D) (rightInv : RightInverse D) :
    Q.inversion = D.inv := by
  have hs : D.inv ≫ Q.atlas.s = Q.atlas.t := D.inv_s
  have hi : Q.atlas.join (𝟙 D.R) D.inv (by rw [hs, Category.id_comp]) =
      𝟙 D.R ≫ Q.atlas.s ≫ Q.atlas.unit := by
    refine (Q.join_input h _ _ _).trans ?_
    refine Eq.trans ?_ ((rightInv (𝟙 D.R)).trans ?_)
    · exact Datum.join_congr (D := D) rfl (Category.id_comp D.inv).symm
    · exact congrArg (fun u ↦ 𝟙 D.R ≫ D.s ≫ u) (unit_of_left Q h left).symm
  exact ((inverse_unique (D := Q.atlas) _ _ _ hi).trans (Category.id_comp _)).symm

include h in
theorem recover_raw (left : LeftUnit D) (rightInv : RightInverse D) : Q.atlas = D := by
  have hu := unit_of_left Q h left
  have hi := inv_of_right Q h left rightInv
  have hm := Q.cocycle_iff.mp h
  cases D
  unfold Representation.atlas
  congr 1

/-- No instance of the groupoid laws on the input is needed. -/
theorem Tests.laws [F.IsStack (Scheme.etaleTopology.over S)] (t : Tests F D)
    (left : LeftUnit D) (rightInv : RightInverse D) : GroupoidLaws D :=
  (recover_raw t.yoneda t.coherent left rightInv) ▸ t.yoneda.groupoidLaws

end
end Positive.Output.StackTransport
