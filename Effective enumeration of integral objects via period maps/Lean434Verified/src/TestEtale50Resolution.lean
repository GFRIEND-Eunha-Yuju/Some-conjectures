import TestEtale50Common
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Etale50
open Strict46 Strict49

variable {S X Y Z : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ Sp ℂ}
  {b : Z ⟶ D.U} {σ : Z ⟶ Sp ℂ} {O : X.Opens}
  {A : AtlasAction D a π} {G : AtlasAction D b σ}
  {k : Z ⟶ X} {p : Y ⟶ X} {hO : A.Saturated O}

namespace Common
variable (F : Common A G k O hO)

/-- A genuine smooth projective resolution, with no action postulated on
its source. The same map `u` is used to pull back both the comparison and
its covers, and satisfies integral lifting. -/
structure SmoothModel (F : Common A G k O hO) where
  M : Resolution.Model (O.ι ≫ π)
  u : M.Y ⟶ F.N
  res : M.Resolves F.t ((F.n ≫ k) ≫ π) u
  onto : Surjective u
  llp : IntegralLLP u
  proj : IsProjective F.n
  base : M.Resolves O.ι π (u ≫ F.n ≫ k)

/-- The finite map is projective here because its *target* is itself
projective over an affine scheme. Pull back an ample bundle to the source. -/
theorem resolution [IsAffine X] [LocallyOfFiniteType π] [IsProjective k]
    (hs : Smooth (O.ι ≫ π)) : Nonempty F.SmoothModel := by
  have : IsQuasiProjective π := IsQuasiProjective.of_affine _
  have := IsProjective.isProper k
  have := IsProjective.isQuasiProjective k
  have := F.finite
  obtain ⟨_,ha⟩ := IsProjective.exists_isAmple k
  have qp := (ha.pull_affine F.n).isQuasiProjective (F.n ≫ k)
  have pr : IsProjective F.n := (isProjective_iff F.n).mpr
    ⟨(IsQuasiProjective.comp_iff F.n k).mp qp,inferInstance⟩
  have : IsOpenImmersion F.t := MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    F.cart.flip inferInstance
  have := F.dom
  have he : F.t ≫ (F.n ≫ k) ≫ π = O.ι ≫ π := by
    rw [← Category.assoc,F.cart.w,Category.id_comp]
  have ex : ∃ (M : Resolution.Model (O.ι ≫ π)) (u : M.Y ⟶ F.N),
      M.Resolves F.t ((F.n ≫ k) ≫ π) u ∧ Surjective u := by
    rw [← he]
    exact resolve_open _ _ (he.symm ▸ hs) F.t.denseRange
  obtain ⟨M,u,hu,onto⟩ := ex
  have := hu.projective
  have := Smooth.isReduced M.π
  have : IsDominant M.j := ⟨M.dense⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant M.j
  have ll : IntegralLLP u := resolveLLP_of_comp M.j u (by rw [hu.comm]; exact F.llp)
  refine ⟨⟨M,u,hu,onto,ll,pr,M.resolves_of ?_ ?_ ?_⟩⟩
  · simpa only [Category.assoc] using hu.over
  · rw [← Category.assoc,hu.comm,F.cart.w,Category.id_comp]
  · have ht : range F.t = (F.n ≫ k) ⁻¹' range O.ι := by
      simpa only [Set.preimage_univ,Set.image_univ] using Scheme.image_preimage_eq_of_isPullback F.cart.flip univ
    rw [← hu.preimage,ht]; exact Subset.rfl

namespace SmoothModel
variable {F} (T : F.SmoothModel) {r : Z ⟶ Y}

/-- The comparison to the old object is the given map, not another choice
of over-base lift. Only surjectivity onto the old object uses `Surjective r`. -/
theorem old [IsProjective p] [IsIso (p ∣_ O)] (hr : r ≫ p = k) :
    T.M.Resolves (sectionOver p O) (p ≫ π) (T.u ≫ F.n ≫ r) := by
  have := IsProjective.isProper p
  have eq : (T.u ≫ F.n ≫ r) ≫ p = T.u ≫ F.n ≫ k := by rw [Category.assoc,Category.assoc,hr]
  have : IsProjective ((T.u ≫ F.n ≫ r) ≫ p) := eq.symm ▸ T.base.projective
  have := IsProjective.of_comp (T.u ≫ F.n ≫ r) p
  have : IsOpenImmersion (sectionOver p O) := MorphismProperty.of_isPullback
    (P := @IsOpenImmersion) (sectionOver_cartesian p O).flip inferInstance
  refine T.M.resolves_of ?_ ?_ ?_
  · rw [← Category.assoc,eq,T.base.over]
  · rw [← Category.assoc,T.res.comm,F.old_square hr]
  · rw [IsolatedCentre.range_section,← T.base.preimage,← eq,O.range_ι]; exact Subset.rfl

theorem joint [IsProjective p] [IsIso (p ∣_ O)] [Surjective k] [Surjective r] (hr : r ≫ p = k) :
    Q478.Res.Glue.Common O.ι π p (F.n ≫ k) (sectionOver p O) F.t T.M (T.u ≫ F.n ≫ r) T.u := by
  have := F.surj
  have := T.onto
  have eq : (T.u ≫ F.n ≫ r) ≫ p = T.u ≫ F.n ≫ k := by rw [Category.assoc,Category.assoc,hr]
  have : Surjective (T.u ≫ F.n ≫ r) := by infer_instance
  refine ⟨eq,T.old hr,T.res,?_,inferInstance,T.onto,?_⟩
  · rw [eq]; exact T.base
  · rw [eq]; infer_instance
end SmoothModel
end Common

#print axioms Common.resolution
#print axioms Common.SmoothModel.old
#print axioms Common.SmoothModel.joint
end Positive.TheoremSix.Isolated.Etale50
