import WholeActionReflection
import WholeActionBase
import WholeCoverSaturation

/-! # Equivariance for a descended arrow

The equivariance of a projection is detected after lifting the source. Its
target need not be separated or even come with a chosen cartesian square.
The last theorem uses the actual projection on a geometric fibre to deal
with schemes carrying different structure maps. -/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech
namespace Positive.Whole.AtlasAction
noncomputable section
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {S B B' X X' Y Y' : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {a' : X' ⟶ D.U}
  {b : Y ⟶ D.U} {b' : Y' ⟶ D.U} {π : X ⟶ B} {π' : X' ⟶ B'}
  {ρ : Y ⟶ B} {ρ' : Y' ⟶ B'} {u : X' ⟶ X} {v : Y' ⟶ Y}
  {q : X ⟶ Y} {q' : X' ⟶ Y'}

section Equivariance
variable {A : AtlasAction D a π} {C : AtlasAction D b ρ}

theorem Equivariant.operator {τ : X' ⟶ B} {H : AtlasAction D a' τ}
    (hu : H.Equivariant A u) (ha : u ≫ a = a') :
    actionPullbackMap D.t a u ha ≫ A.act = H.act ≫ u := by
  have k := A.on_arrows (actionPullbackMap D.t a u ha)
  rw [actionPullbackMap_fst,actionPullbackMap_snd] at k
  exact A.unique k (hu H.universal_carries)

theorem Equivariant.cancel_left {τ : X' ⟶ B} {H : AtlasAction D a' τ}
    [Flat u] [Surjective u] (hu : H.Equivariant A u) (hc : H.Equivariant C (u ≫ q)) :
    A.Equivariant C q := by
  intro P r x y h
  let f := pullback.fst x u
  let w := pullback.snd x u
  have : Epi f := Flat.epi_of_flat_of_surjective f
  have hw : w ≫ u = f ≫ x := pullback.condition.symm
  obtain ⟨w',hw',h'⟩ := H.lift_graph hu.anchor (hu.operator hu.anchor) h f w hw
  have k := hc h'
  rw [← Category.assoc w u,← Category.assoc w' u,hw,hw',Category.assoc,Category.assoc] at k
  exact Carries.cancel f k
end Equivariance

/-- Descend a whole equivariant map. Only the geometric transport operator
has to have been spread out: all tests on its graph follow from that one
identity. The explicit comparison on anchors permits reassociation. -/
theorem reflect_over {t : B' ⟶ B} [Surjective u] [Flat u]
    (A : AtlasAction D a' π') (C : AtlasAction D b ρ) (C' : AtlasAction D b' ρ')
    (ha : u ≫ a = a') (ht : u ≫ π = π' ≫ t) (hq : u ≫ q = q' ≫ v)
    (hv : (C'.compBase t).Equivariant C v) (he : A.Equivariant C' q')
    {g : pullback D.t a ⟶ X} (hm : actionPullbackMap D.t a u ha ≫ g = A.act ≫ u) :
    ∃ H : AtlasAction D a π, H.act = g ∧ (A.compBase t).Equivariant H u ∧ H.Equivariant C q := by
  obtain ⟨H,hg,hh⟩ := A.reflect ha hm ht
  have hu : (A.compBase t).Equivariant H u := hh
  refine ⟨H,hg,hu,hu.cancel_left ?_⟩
  rw [hq]
  intro P r x y k
  simpa only [Category.assoc] using hv (he k)

/-- On any field model compatible with the upper operator, the action
exists and is uniquely determined. No action on the smaller source is
required as input. -/
theorem reflect_cover {K L : Type} [Field K] [Field L] {i : K →+* L}
    {σ : Y ⟶ Sp K} {σ' : Y' ⟶ Sp L} (sy : IsPullback v σ' σ (Sp.map i))
    (sq : IsPullback u q' q v) (A : AtlasAction D a' (q' ≫ σ'))
    (C : AtlasAction D b σ) (C' : AtlasAction D b' σ') (ha : u ≫ a = a')
    (hv : (C'.compBase (Sp.map i)).Equivariant C v) (he : A.Equivariant C' q')
    {g : pullback D.t a ⟶ X} (hm : actionPullbackMap D.t a u ha ≫ g = A.act ≫ u) :
    ∃! H : AtlasAction D a (q ≫ σ), (A.compBase (Sp.map i)).Equivariant H u ∧
      H.Equivariant C q := by
  have sx := sq.paste_vert sy
  obtain ⟨_,hs,hf⟩ := field_fpqc i
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sx.flip hs
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sx.flip hf
  obtain ⟨H,hg,hu,hq⟩ := reflect_over A C C' ha sx.w sq.w hv he hm
  refine ⟨H,⟨hu,hq⟩,?_⟩
  rintro J ⟨hj,_⟩
  let k := actionPullbackMap D.t a u ha
  have sk := actionPullbackMap_square D.t a u ha
  have : Flat k := MorphismProperty.of_isPullback (P := @Flat) sk.flip inferInstance
  have : Surjective k := MorphismProperty.of_isPullback (P := @Surjective) sk.flip inferInstance
  have : Epi k := Flat.epi_of_flat_of_surjective k
  have h : J.act = H.act := (cancel_epi k).mp ((hj.operator ha).trans (hu.operator ha).symm)
  cases J; cases H; rw [AtlasAction.mk.injEq]; exact h

#print axioms Equivariant.operator
#print axioms Equivariant.cancel_left
#print axioms reflect_over
#print axioms reflect_cover
end
end Positive.Whole.AtlasAction
