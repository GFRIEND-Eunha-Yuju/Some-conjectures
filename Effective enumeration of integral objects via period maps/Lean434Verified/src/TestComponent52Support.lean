import TestComponent52Patch

/-! # Test the period quotient on a clopen in the specified smooth modification

The map to the prescribed finite part is constructed by integral lifting
along the dense open of the support; no lift of the entire modification
through a selected component of the normalization is required. -/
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
open Strict46 Strict49 Normal51
variable {X M : Scheme.{0}} {π : X ⟶ Sp ℂ} [IsSFT π] {p : M ⟶ X}
  [IsIso (p ∣_ π.smoothLocus)] [Smooth (p ≫ π)] [QuasiCompact (p ≫ π)]
  {T B : SchFT ℂ}

/-- The support is smooth and closed as well as open. Thus a finite étale
cover of it is already finite étale over the whole modification. -/
theorem smooth_support (t : T ⟶ B) (k : B.X ⟶ X) [IsFinite k] (hk : k ≫ π = B.π)
    [IsOpenImmersion (t.hom ≫ k)] (hr : range (t.hom ≫ k) ⊆ (π.smoothLocus : Set X)) :
    ∃ (U : M.Opens) (_ : IsClosedImmersion U.ι) (j : T.X ⟶ U.toScheme) (q : U.toScheme ⟶ B.X),
      IsOpenImmersion j ∧ IsDominant j ∧ j ≫ q = t.hom ∧ q ≫ k = U.ι ≫ p ∧
      q ≫ B.π = U.ι ≫ p ≫ π ∧ j ≫ U.ι ≫ p = t.hom ≫ k := by
  let O := π.smoothLocus
  let w := IsOpenImmersion.lift O.ι (t.hom ≫ k) (by rw [O.range_ι]; exact hr)
  let d := w ≫ sectionOver p O
  have hd : d ≫ p = t.hom ≫ k := by
    unfold d
    rw [Category.assoc,(sectionOver_cartesian p O).w,Category.id_comp]
    exact IsOpenImmersion.lift_fac ..
  have : IsOpenImmersion (sectionOver p O) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (sectionOver_cartesian p O).flip inferInstance
  have : IsOpenImmersion d := by unfold d w; infer_instance
  obtain ⟨U,hU,j,hj,dj,je,-⟩ := clopen_support (p ≫ π) d
  let σ := U.ι ≫ p ≫ π
  have : Smooth σ := by unfold σ; infer_instance
  have := LocallyOfFiniteType.isLocallyNoetherian σ
  have := QuasiCompact.compactSpace_of_compactSpace σ
  have : AlgebraicGeometry.IsNoetherian U.toScheme := {}
  have ll := normal_open_llp (fun x ↦ ⟨(σ.smoothAt x).isDomain,normal_of_smooth σ x⟩) j
  have fac : j ≫ U.ι ≫ p = t.hom ≫ k := by rw [← Category.assoc,je,hd]
  obtain ⟨q,hq,eq⟩ := ll.lift (i := k) (a := t.hom) (b := U.ι ≫ p) fac.symm
  refine ⟨U,hU,j,q,hj,dj,hq,eq,?_,fac⟩
  rw [← hk,← Category.assoc,eq,Category.assoc]

#print axioms smooth_support
end Positive.Whole.Component52
end
