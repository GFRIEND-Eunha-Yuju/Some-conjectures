import TestComponent52Apply
import TestPositive51Sheet

/-! # Extending just the finite pullback of an invariant quotient

On the pullback of the positive cover we keep its projection, not its
coarse image.  This gives dominance even for a disconnected cover and
makes invariance a scheme-theoretic assertion on arbitrary tests. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open AtlasAction.ArithmeticStage
variable {S X M V : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {C : AtlasAction D a π} {T O A : SchFT ℂ} {p : M ⟶ X} {i : T.X ⟶ X}

/-- No action, choice of component, dominance or map to a general type
model has to be supplied on the extension itself. -/
theorem target_of_extension (hi : i ≫ π = T.π) (E : AtlasAction D (i ≫ a) T.π)
    (he : E.Equivariant C i) (g : T ⟶ O) [Surjective g.hom]
    (hg : ∀ {Y : Scheme.{0}} {r : Y ⟶ D.R} {x y : Y ⟶ T.X},
      Carries E.act r x y → y ≫ g.hom = x ≫ g.hom)
    (τ : A ⟶ O) (target : OpenTarget A) (f : V ⟶ M) [IsFinite f] [Etale f]
    (d : pullback g.hom τ.hom ⟶ V) [IsOpenImmersion d]
    (h : d ≫ f ≫ p = pullback.fst g.hom τ.hom ≫ i) : HasTargetSheet C p := by
  let G : AtlasAction D (i ≫ a) g.hom :=
    { act := E.act, source := E.source, «over» := hg E.universal_carries,
      unit := E.unit, cocycle := E.cocycle }
  let u := pullback.fst g.hom τ.hom
  let v := pullback.snd g.hom τ.hom
  have sq : IsPullback u v g.hom τ.hom := IsPullback.of_hasPullback ..
  let L := (G.baseChange sq).compBase A.π
  have eq : L.Equivariant C (d ≫ f ≫ p) := by
    rw [h]
    intro Y r x y hxy
    have k : Carries E.act r (x ≫ u) (y ≫ u) := ((G.carries_baseChange_iff sq).mp hxy).1
    simpa only [Category.assoc] using he k
  have eπ : d ≫ f ≫ p ≫ π = v ≫ A.π := by
    rw [← Category.assoc f p π,← Category.assoc d (f ≫ p) π,h,Category.assoc,hi,← g.over,← Category.assoc,sq.w,
      Category.assoc,τ.over]
  let H : (pullback g.hom τ.hom : Scheme.{0}).Opens := ⊤
  have : IsDominant H.ι := ⟨by rw [DenseRange,H.range_ι]; exact dense_univ⟩
  have : Surjective v := MorphismProperty.of_isPullback (P := @Surjective) sq inferInstance
  refine ⟨_,_,f,inferInstance,inferInstance,d,inferInstance,_,_,L,eq,eπ,H,?_,A,H.ι ≫ v,
    inferInstance,?_,Category.assoc ..,target⟩
  · simp [AtlasAction.Saturated,H]
  · intro Y r x y hxy
    simpa only [Category.assoc] using ((G.carries_baseChange_iff sq).mp hxy).2

#print axioms target_of_extension
end Positive.Whole.Component52
end
