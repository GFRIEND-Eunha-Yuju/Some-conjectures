import WholeArrowDescent
import WholeEquivariantDescent

/-! # A geometric action descends to a finite extension

The input is an action over the algebraic closure on an object whose anchor
already has a number field model. Only the action operator is spread. All
its laws on arbitrary tests and its comparison with the given geometric
action follow by faithfully flat reflection. -/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4500
set_option backward.isDefEq.respectTransparency false
variable {K : IntermediateField ℚ ℂ} [NumberField K]
  {S X₀ X : Scheme.{0}} {D : Atlas S} {π : X₀ ⟶ Sp K} {ρ : X ⟶ Sp qbar}
  {p : X ⟶ X₀} {a₀ : X₀ ⟶ D.U} {a : X ⟶ D.U}

/-- The field bound applies to *every* compatible model over every larger
number field. This formulation allows taking composita after the fact. -/
theorem descend_action [QuasiCompact D.t] [QuasiSeparated D.t]
    [QuasiCompact π] [QuasiSeparated π] [LocallyOfFiniteType π]
    (sx : IsPullback p ρ π (jointBase K)) (ha : p ≫ a₀ = a) (A : AtlasAction D a ρ) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L) (h : K ≤ L),
      ∀ (F : IntermediateField ℚ ℂ) [NumberField F] (hLF : L ≤ F)
        {XF : Scheme.{0}} {u : XF ⟶ X₀} {τ : XF ⟶ Sp F} {v : X ⟶ XF} {aF : XF ⟶ D.U},
        IsPullback u τ π (Sp.map (IntermediateField.inclusion (h.trans hLF)).toRingHom) →
        IsPullback v ρ τ (jointBase F) → v ≫ u = p → u ≫ a₀ = aF →
        ∃! C : AtlasAction D aF τ, (A.compBase (jointBase F)).Equivariant C v := by
  have : LocallyOfFinitePresentation π := LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
    inferInstance
  have sk := (actionPullbackMap_square D.t a₀ p ha).paste_vert sx
  obtain ⟨L,hL,h,d⟩ := descend_arrow_to_models sk sx A.act A.over
  refine ⟨L,hL,h,?_⟩
  intro F hF hLF XF u τ v aF su sv ev hu
  have hv : v ≫ aF = a := by rw [← hu,← Category.assoc,ev,ha]
  have ku := (actionPullbackMap_square D.t a₀ u hu).paste_vert su
  have kv := (actionPullbackMap_square D.t aF v hv).paste_vert sv
  have hk : actionPullbackMap D.t aF v hv ≫ actionPullbackMap D.t a₀ u hu =
      actionPullbackMap D.t a₀ p ha := by
    apply pullback.hom_ext
    · rw [Category.assoc,actionPullbackMap_fst, actionPullbackMap_fst,actionPullbackMap_fst]
    · rw [Category.assoc,actionPullbackMap_snd,actionPullbackMap_snd_assoc,
        actionPullbackMap_snd,ev]
  obtain ⟨g,⟨hp,hm,hg⟩,uniq⟩ := d F hLF ku su kv sv hk ev
  obtain ⟨C,hC,hproj⟩ := A.reflect_field hv hm sv sv.w
  refine ⟨C,hproj,?_⟩
  intro E he
  have heq : E.act = C.act := by
    rw [hC]
    have ho : actionPullbackMap D.t aF v hv ≫ E.act = A.act ≫ v := he.operator hv
    have hpb : IsPullback (actionPullbackMap D.t aF v hv) A.act E.act v := by
      apply IsPullback.of_bot _ ho sv
      rw [A.over,E.over]
      exact kv
    exact uniq _ ⟨E.over,ho,hpb⟩
  cases E; cases C; rw [AtlasAction.mk.injEq]; exact heq

#print axioms descend_action
end
end Positive.Whole
