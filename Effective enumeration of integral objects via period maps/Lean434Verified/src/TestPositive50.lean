import TestStrict49Atlas
import OrbitRestriction

/-! # §6. Strict comparison on the positive summand of a finite node

Use the very `Part` and arrow resolution supplied by `Split.modify`. The
strict action lives on the new blowup. The old smooth model and this
blowup are compared over the smaller, actual good open of that `Part`.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open TopologicalSpace Set OAI.NumberTheory.Transcendence
open Positive Positive.Active Positive.PathGeneration Positive.Resolved Positive.Whole
open Q478.Res Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Positive.TheoremSix.Isolated.Strict49

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
  {P : Resolution.Model (J.reduced.obj.π.smoothLocus.ι ≫ J.reduced.obj.π)}
  {p : P.Y ⟶ J.reduced.obj.X}

/-- Joint witnesses, not separate existences for the two models. The large
open of `E` need not be smooth on the finite node. Only the smaller `A.U`
is used to resolve both models, with equality in the *raw* pullback. -/
def PositiveRefinement (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (f : I.obj ⟶ J.obj) (S : Split I) : Prop :=
  ∃ (A : Part S.complex J (S.inc ≫ f) hp) (_ : A.Arrows)
    (E : Refinement S.complex (A.g.hom ⁻¹ᵁ J.reduced.obj.π.smoothLocus)
      (pullback.snd p A.g.hom))
    (j : A.U.toScheme ⟶ E.K.blowup) (M : Resolution.Model (A.U.ι ≫ S.complex.obj.π))
    (a : M.Y ⟶ A.N.Y) (b : M.Y ⟶ E.K.blowup),
    S.atlas.s ⁻¹ᵁ A.U = S.atlas.t ⁻¹ᵁ A.U ∧
    E.D.Saturated (E.K.π ⁻¹ᵁ A.U) ∧
    Common A.U.ι S.complex.obj.π A.q E.K.π A.N.j j M a b ∧
    a ≫ pullback.lift A.b A.q A.comm = b ≫ E.r ∧
    range (pullback.lift A.b A.q A.comm) = range E.r

/-- Only the original node's base equality and two original endpoint squares
are inputs. The split may be fixed by another construction beforehand. -/
theorem positive_refinement [GroupoidLaws B] [IsAffine R.U]
    [AlgebraicGeometry.IsReduced I.obj.X] (hb : I.base = B.p)
    (hp : P.Resolves J.reduced.obj.π.smoothLocus.ι J.reduced.obj.π p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (f : I.obj ⟶ J.obj) [IsFinite f.hom]
    (l : B.R ⟶ R.R) (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom)
    (S : Split I) : PositiveRefinement hp f S := by
  obtain ⟨A,⟨F⟩⟩ := S.modify hp f dim
  obtain ⟨us,ut⟩ := S.restrict_squares f l hu hv
  have : GroupoidLaws S.atlas := restriction_laws S.e S.sat
  have : AlgebraicGeometry.IsReduced S.complex.obj.X := Smooth.isReduced S.e.hom
  have hb' : S.complex.base = S.atlas.p := restriction_base hb S.e S.sat
  obtain ⟨E,j,M,a,b,sat,c,eq,im⟩ := part_refinement A hb' dim (S.arrow ≫ l) us ut
  exact ⟨A,F,E,j,M,a,b,A.saturated _ us ut,sat,c,eq,im⟩

/-- Choose a single comparison for the given dense-open resolution *before*
all nodes. There is no smoothness, normality or dimension bound on a node. -/
theorem positive_nodes [IsAffine R.U] {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X}
    [IsOpenImmersion i] {L : Resolution.Model (i ≫ J.reduced.obj.π)}
    {r : L.Y ⟶ J.reduced.obj.X} (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    ∃ C : Comparison J hr, ∀ {B : Atlas (Sp ℂ)} (I : ComplexAtlas B) [GroupoidLaws B]
      [AlgebraicGeometry.IsReduced I.obj.X], I.base = B.p →
      ∀ (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R),
      l ≫ R.s = B.s ≫ f.hom → l ≫ R.t = B.t ≫ f.hom →
      ∃ S : Split I, PositiveRefinement C.hp f S := by
  obtain ⟨C⟩ := compare_exists hr hi
  refine ⟨C,?_⟩
  intro B I _ _ hb f _ l hu hv
  obtain ⟨S⟩ := split_exists I
  exact ⟨S,positive_refinement hb C.hp dim f l hu hv S⟩

#print axioms PositiveRefinement
#print axioms positive_refinement
#print axioms positive_nodes
end Positive.TheoremSix.Isolated.Strict49
