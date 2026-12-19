import TestEtale50Endpoints

/-! # Comparing before choosing a cover: the isolated case of §6

The general comparison keeps the exact image, including for an old model
with vertical components. For the glued intrinsic model it gives an honest
common resolution and a simultaneous resolution of the two atlas legs. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Resolved Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49

variable {S X Y : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}

private theorem smooth_open (π : X ⟶ Sp ℂ) [LocallyOfFiniteType π] :
    Smooth (π.smoothLocus.ι ≫ π) := by
  rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
  exact top_unique fun x _ ↦ x.property

/-- From the orbit comparison, not from a chosen strict action on `Y`.
The total image is calculated on the smooth comparison itself. -/
theorem isolated [GroupoidLaws D] [LocallyOfFiniteType π] [QuasiCompact D.t]
    [IsSeparated π] [AlgebraicGeometry.IsReduced X] [IsAffine X]
    (A : AtlasAction D a π) (b : Sp ℂ ⟶ S) (hb : a ≫ D.p = π ≫ b)
    (dim : topologicalKrullDim ↥((π.smoothLocus : Set X)ᶜ) ≤ 0)
    (p : Y ⟶ X) [IsProjective p] [IsIso (p ∣_ π.smoothLocus)] :
    ∃ (K : X.IdealSheafData) (G : AtlasAction D (K.π ≫ a) (K.π ≫ π))
      (F : Common A G K.π π.smoothLocus (IsolatedCentre.smooth_open A))
      (T : F.SmoothModel) (r : K.blowup ⟶ Y),
      IsProjective K.π ∧ A.StableCentre K ∧ G.Equivariant A K.π ∧ r ≫ p = K.π ∧
      T.M.Resolves (sectionOver p π.smoothLocus) (p ≫ π) (T.u ≫ F.n ≫ r) ∧
      range (T.u ≫ F.n ≫ r) = closure (p ⁻¹' (π.smoothLocus : Set X)) ∧
      (Dense (p ⁻¹' (π.smoothLocus : Set X)) → Q478.Res.Glue.Common π.smoothLocus.ι π
        p (F.n ≫ K.π) (sectionOver p π.smoothLocus) F.t T.M (T.u ≫ F.n ≫ r) T.u) := by
  obtain ⟨K,_,st,proj,iso,_,den,sur,⟨G,hg⟩,r,hr,_,_,im,sr⟩ :=
    IsolatedCentre.compare_isolated A b hb dim p
  have := IsProjective.isProper K.π
  obtain ⟨F⟩ := common (IsolatedCentre.smooth_open A) hg (smooth_open π) den
  obtain ⟨T⟩ := F.resolution (smooth_open π)
  refine ⟨K,G,F,T,r,proj,st,hg,hr,T.old hr,?_,fun d ↦ ?_⟩
  · have := F.surj
    have := T.onto
    change range (r ∘ (F.n ∘ T.u)) = _
    rw [range_comp,range_comp,T.u.surjective.range_eq,image_univ,F.n.surjective.range_eq,image_univ,im]
  · have := sr.mpr d
    exact T.joint hr

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {O : B.U.Opens} {p : Y ⟶ B.U}

/-- One family of witnesses for all covers. The old map, its chosen inverse
on `O`, the normal comparison, smooth model and arrow model are fixed first. -/
structure Stage (I : ComplexAtlas B) (O : B.U.Opens) (p : Y ⟶ B.U) where
  iso : IsIso (p ∣_ O)
  E : Refinement I O p
  sur : Surjective E.r
  F : Common (trivialAction I) E.D E.K.π O E.input.unit_sat
  T : F.SmoothModel
  joint : letI := iso
          Q478.Res.Glue.Common O.ι I.obj.π p (F.n ≫ E.K.π) (sectionOver p O) F.t T.M
            (T.u ≫ F.n ≫ E.r) T.u
  arrows : Endpoints T

/-- For the specified old model on the original atlas the comparison is
surjective without a further density premise on that model. -/
theorem original_stage [GroupoidLaws R] [IsAffine R.U] (J : ComplexAtlas R)
    (hb : J.base = R.p)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (S : Split J.reduced) (M : Intrinsic S.complex) :
    Nonempty (Stage J.reduced J.reduced.obj.π.smoothLocus (entire S M.A.q)) := by
  obtain ⟨E,sr⟩ := Strict49.original_refinement J hb dim S M
  obtain ⟨_,pr,ip⟩ := Strict49.original_model J dim S M
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have := E.proj
  have := IsProjective.isProper E.K.π
  have := E.iso
  have := E.surj
  have hs := smooth_open J.reduced.obj.π
  obtain ⟨F⟩ := common E.input.unit_sat E.equiv hs E.dense
  obtain ⟨T⟩ := F.resolution hs
  obtain ⟨D⟩ := endpoints T E.input.dense
  exact ⟨⟨ip,E,sr,F,T,T.joint E.comm,D⟩⟩

#print axioms isolated
#print axioms original_stage
end Positive.TheoremSix.Isolated.Etale50
