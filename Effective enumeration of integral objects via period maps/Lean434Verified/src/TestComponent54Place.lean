import TestComponent54Reduction

/-! # Descent of ambient isolated singularities from the specified place
The reduced fibre is compared by the universal property of the reduction,
including on non-reduced tests, rather than by a pointwise identification. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.TheoremSix.Isolated
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open AtlasReduction
variable {S X Y : Scheme.{0}} {D : Atlas S} {K L : Type} [Field K] [Field L] [CharZero K]
  {b : Sp K ⟶ S} {a : X ⟶ D.U} {π : X ⟶ Sp K} [LocallyOfFiniteType π]

/-- The pullback of the reduction is reduced in characteristic zero. -/
theorem reduced_fibre_square {w : Y ⟶ X} {τ : Y ⟶ Sp L} {σ : K →+* L}
    (s : IsPullback w τ π (Sp.map σ)) :
    IsPullback (redMap w) (ι Y ≫ τ) (ι X ≫ π) (Sp.map σ) := by
  have h := IsPullback.of_hasPullback (ι X) w
  have := isReduced_field_baseChange (h.paste_vert s)
  obtain ⟨l,hl⟩ := exists_lift (pullback.snd (ι X) w)
  have hr : IsPullback (redMap w) (ι Y) (ι X) w := by
    refine IsPullback.mk' (redMap_ι w) (fun _ _ _ _ he ↦ (cancel_mono (ι Y)).mp he) ?_
    intro T p q e
    let k := pullback.lift p q e ≫ l
    have hk : k ≫ ι Y = q := by unfold k; rw [Category.assoc,hl,pullback.lift_snd]
    refine ⟨k,(cancel_mono (ι X)).mp ?_,hk⟩
    rw [Category.assoc,redMap_ι,← Category.assoc,hk,e]
  exact hr.paste_vert s

/-- Only the original ambient singularity bound at one extension is needed. -/
theorem reduced_ambient_finite {R : Atlas (Sp ℂ)} {J : ComplexAtlas R}
    (s : IsPullback π a b D.p) {σ : K →+* ℂ}
    (P : RelativeScalarAtlas D (Sp.map σ ≫ b) J)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0) :
    (( (ι X ≫ π).smoothLocus : Set (red X))ᶜ).Finite := by
  have := J.reduced.objFT
  have := LocallyOfFiniteType.jacobsonSpace J.reduced.obj.π
  have := LocallyOfFiniteType.isLocallyNoetherian J.reduced.obj.π
  have := QuasiCompact.compactSpace_of_compactSpace J.reduced.obj.π
  have : AlgebraicGeometry.IsNoetherian J.reduced.obj.X := {}
  have hf := (IsolatedCentre.closed_complement J.reduced.obj.π.smoothLocus.isOpen
    (ResolutionFinite.finite_singular_of_dim_le_zero J.reduced.obj.π dim)).1
  have h := P.base.flip.of_right' s.flip
  let w := s.flip.lift P.u (J.base ≫ Sp.map σ) (by rw [Category.assoc,P.base.w])
  have sq : IsPullback (redMap w) J.reduced.obj.π (ι X ≫ π) (Sp.map σ) := reduced_fibre_square h
  have : Surjective (redMap w) := MorphismProperty.of_isPullback
    (P := @Surjective) sq.flip (field_fpqc σ).2.1
  rw [← smoothLocus_field_pullback sq] at hf
  refine (hf.image (redMap w)).subset ?_
  intro x hx
  obtain ⟨y,rfl⟩ := (redMap w).surjective x
  exact ⟨y,hx,rfl⟩

#print axioms reduced_fibre_square
#print axioms reduced_ambient_finite
end Positive.Whole.Component52
end
