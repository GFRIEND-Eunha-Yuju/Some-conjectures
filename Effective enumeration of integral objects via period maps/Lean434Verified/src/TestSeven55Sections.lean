import TestSeven55Base

noncomputable section
namespace Q478.TheoremSeven.Seven55
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open Q478.Branch Q478.Branch.Surface Q478.Branch.Surface.Resolution Q478.Cone.QuotientModel
open Positive Positive.PlaceInput Positive.Active Positive.Active.RelativeDiagonal Positive.PathGeneration
open Positive.Output.AtlasComparison Positive.Output.StackTransport Positive.Whole.Seven44 Seven53
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500
open Q478.Branch.Surface.Sections

/-! # Transport of actual extending points and the essential-image skeleton -/

variable {X : Scheme.{0}} (p : X ⟶ Sp Ground)

abbrev overOpen := p ≫ baseIso.hom

private theorem inv_square : presentation.generic ≫ baseIso.inv = fieldIso.inv ≫ Seven53.genericPoint := by
  apply (cancel_epi fieldIso.hom).mp
  rw [← Category.assoc, ← generic_square, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

/-- Restricting the section transported across the base isomorphism changes
its rational fibre by precomposing with exactly the inverse field isomorphism. -/
def extensions : extending p Seven53.genericPoint ≃ extending (overOpen p) presentation.generic where
  toFun x := by
    refine ⟨fieldIso.inv ≫ x.val, ?_⟩
    obtain ⟨x,hx,e,he,h⟩ := x
    refine ⟨?_, baseIso.inv ≫ e, ?_, ?_⟩
    · dsimp only
      unfold overOpen
      rw [Category.assoc, ← Category.assoc x, hx, generic_square, Iso.inv_hom_id_assoc]
    · unfold overOpen
      rw [Category.assoc, ← Category.assoc e, he, Category.id_comp, Iso.inv_hom_id]
    · dsimp only
      rw [← Category.assoc, inv_square, Category.assoc, h]
  invFun x := by
    refine ⟨fieldIso.hom ≫ x.val, ?_⟩
    obtain ⟨x,hx,e,he,h⟩ := x
    refine ⟨?_, baseIso.hom ≫ e, ?_, ?_⟩
    · dsimp only
      apply (cancel_mono baseIso.hom).mp
      rw [Category.assoc, Category.assoc, generic_square]; exact congrArg (fieldIso.hom ≫ ·) hx
    · apply (cancel_mono baseIso.hom).mp
      rw [Category.assoc, Category.assoc, Category.id_comp]
      change baseIso.hom ≫ e ≫ overOpen p = _
      rw [he,Category.comp_id]
    · dsimp only
      rw [← Category.assoc, generic_square, Category.assoc, h]
  left_inv x := by
    obtain ⟨x,hx,e,he,h⟩ := x
    apply Subtype.ext
    exact Iso.hom_inv_id_assoc fieldIso x
  right_inv x := by
    obtain ⟨x,hx,e,he,h⟩ := x
    apply Subtype.ext
    exact Iso.inv_hom_id_assoc fieldIso x

def classEquiv : Skeleton (restrictStack (points p) Seven53.genericPoint).EssImageSubcategory ≃
    Skeleton (restrictStack (points (overOpen p)) presentation.generic).EssImageSubcategory :=
  (classesEquiv p Seven53.genericPoint).symm.trans
    ((extensions p).trans (classesEquiv (overOpen p) presentation.generic))

theorem on_open [IsSeparated p] (h : PresentedInfinite p Seven53.genericPoint) :
    PresentedInfinite (overOpen p) presentation.generic := by
  have : IsAffine X := h.2.1
  have : LocallyOfFiniteType p := h.2.2.1
  have : Infinite (Skeleton (restrictStack (points p) Seven53.genericPoint).EssImageSubcategory) :=
    h.2.2.2.2.2.2
  exact presented _ _ (by unfold overOpen; infer_instance)
    (Infinite.of_injective _ (classEquiv p).injective)

abbrev surfaceP := overOpen surfaceProjection
abbrev coneP := overOpen coneProjection

theorem open_presentations : PresentedInfinite surfaceP presentation.generic ∧
    PresentedInfinite coneP presentation.generic :=
  ⟨on_open _ both_presented.1, on_open _ both_presented.2⟩

end Q478.TheoremSeven.Seven55
end
