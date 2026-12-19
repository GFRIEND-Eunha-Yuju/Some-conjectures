import TestStrict46Restrict
import TestStrict46Ready
import OAI.NumberTheory.Transcendence.Geo.Proj.ProjectiveClopen
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open Topology TopologicalSpace Filter Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Q478.Hodge Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.ResolutionGerms Positive.ResolutionAnalytic Positive.OrderComparison Positive.Resolved
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.TheoremSix.Isolated.Strict46
open CategoryTheory.Limits Frame44 Whole Part.Arrows
open NodeCharts FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
open scoped TensorProduct
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} {hΓ : Γ ≤ realIsometries D.Q}

variable {B R : Atlas (Sp ℂ)} {I : ComplexAtlas B} {J : ComplexAtlas R}
open OAI.NumberTheory.Vojta.Geometry

section Coproduct
variable {X Y Z : Scheme.{0}}

/-- Global projectivity, not just projectivity locally on the target. -/
theorem projective_sum (a : X ⟶ Z) (b : Y ⟶ Z) [IsProjective a] [IsProjective b] :
    IsProjective (coprod.desc a b) := by
  let D : Bool → Scheme.{0} := fun t ↦ if t then X else Y
  let p : (t : Bool) → D t ⟶ X ⨿ Y := fun t ↦ match t with
    | true => coprod.inl
    | false => coprod.inr
  have : ∀ i, IsOpenImmersion (p i) := by
    intro i; cases i <;> simp only [p] <;> infer_instance
  have k := isCompl_range_inl_inr X Y
  have : ∀ i, IsClosedImmersion (p i) := by
    intro i
    apply IsClosedImmersion.of_isPreimmersion
    cases i
    · change IsClosed (range (coprod.inr : Y ⟶ X ⨿ Y)); rw [← k.compl_eq]
      exact (coprod.inl : X ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl
    · change IsClosed (range (coprod.inl : X ⟶ X ⨿ Y)); rw [k.eq_compl]
      exact (coprod.inr : Y ⟶ X ⨿ Y).isOpenEmbedding.isOpen_range.isClosed_compl
  have cov (x : ↥(X ⨿ Y)) : ∃ i, x ∈ range (p i) := by
    by_cases hx : x ∈ range (coprod.inl : X ⟶ X ⨿ Y)
    · exact ⟨true,hx⟩
    · refine ⟨false,?_⟩
      change x ∈ range (coprod.inr : Y ⟶ X ⨿ Y); rw [← k.compl_eq]; exact hx
  apply (IsProjective.iff_clopen_cover _ p cov).mpr
  intro i; cases i
  · change IsProjective (coprod.inr ≫ coprod.desc a b); rw [coprod.inr_desc]; infer_instance
  · change IsProjective (coprod.inl ≫ coprod.desc a b); rw [coprod.inl_desc]; infer_instance
end Coproduct

variable (S : Split I)

theorem zero_square {X : Scheme.{0}} (a : X ⟶ S.atlas.U) :
    IsPullback coprod.inr (𝟙 _) (entire S a) S.zero.ι := by
  refine (IsOpenImmersion.isPullback (𝟙 _) coprod.inr S.zero.ι (entire S a)
    (by rw [Category.id_comp,entire,coprod.inr_desc]; rfl) ?_).flip
  rw [S.zero.opensRange_ι]
  apply SetLike.coe_injective
  rw [Scheme.Hom.coe_preimage,Scheme.Hom.coe_opensRange]
  have k := isCompl_range_inl_inr X S.zero.toScheme
  ext z
  by_cases hz : z ∈ range (coprod.inr : S.zero.toScheme ⟶ X ⨿ S.zero.toScheme)
  · refine iff_of_true ?_ hz
    obtain ⟨v,rfl⟩ := hz
    change ((coprod.inr ≫ entire S a) : S.zero.toScheme ⟶ B.U) v ∈ S.zero
    rw [entire,coprod.inr_desc]; exact v.property
  · refine iff_of_false ?_ hz
    have hz' : z ∈ range (coprod.inl : X ⟶ X ⨿ S.zero.toScheme) := by rw [k.eq_compl]; exact hz
    obtain ⟨v,rfl⟩ := hz'
    change ¬ ((coprod.inl ≫ entire S a) : X ⟶ B.U) v ∈ S.zero
    rw [entire,coprod.inl_desc]
    change S.e.hom (a v) ∈ (S.zero : Set B.U)ᶜ
    rw [← S.positive]; exact mem_range_self _

variable (M : Intrinsic S.complex)

theorem entire_iso : IsIso (entire S M.A.q ∣_ I.obj.π.smoothLocus) := by
  have u := M.A.resolves.isPullback.paste_horiz (positive_square S M.A.q)
  have l := (isIso_iff_range_subset_isoLocus u).mp (by infer_instance)
  have r := (isIso_iff_range_subset_isoLocus (zero_square S M.A.q)).mp (by infer_instance)
  apply isIso_restrict_iff.mpr
  intro x hx
  by_cases h : x ∈ S.zero
  · apply r; rw [S.zero.range_ι]; exact h
  obtain ⟨z,rfl⟩ : x ∈ range S.e.hom := by rw [S.positive]; exact h
  have k : z ∈ M.A.U := by
    rw [M.regular]
    change S.e.hom z ∈ I.obj.π.smoothLocus at hx
    rw [smooth_at_image,S.e.over] at hx
    exact hx.formal
  exact l ⟨⟨z,k⟩,rfl⟩

/-- The glued scheme is a projective modification of the original node,
with no shrinkage of the smooth locus. -/
structure Geometry : Prop where
  proj : IsProjective (entire S M.A.q)
  surj : Surjective (entire S M.A.q)
  smooth : Smooth (structureMap S M.A.N.π)
  «over» : entire S M.A.q ≫ I.obj.π = structureMap S M.A.N.π
  dense : Dense (I.obj.π.smoothLocus : Set B.U)
  sat : B.s ⁻¹ᵁ I.obj.π.smoothLocus = B.t ⁻¹ᵁ I.obj.π.smoothLocus
  iso : IsIso (entire S M.A.q ∣_ I.obj.π.smoothLocus)

theorem geometry [AlgebraicGeometry.IsReduced I.obj.X] : Geometry S M := by
  have := M.A.resolves.projective
  have := IsProjective.of_isClosedImmersion S.e.hom
  have := IsProjective.comp M.A.q S.e.hom
  have := IsClosedImmersion.of_isPreimmersion S.zero.ι (by rw [S.zero.range_ι]; exact S.closed)
  have := IsProjective.of_isClosedImmersion S.zero.ι
  have := S.zero_smooth
  refine ⟨projective_sum _ S.zero.ι,?_,?_,?_,I.obj.π.dense_smoothLocus_of_perfectField,?_,entire_iso S M⟩
  · rw [surjective_iff]
    intro x
    by_cases h : x ∈ S.zero
    · refine ⟨(coprod.inr : S.zero.toScheme ⟶ M.A.N.Y ⨿ S.zero.toScheme) ⟨x,h⟩,?_⟩
      rw [← Scheme.Hom.comp_apply,entire,coprod.inr_desc]; rfl
    obtain ⟨z,rfl⟩ : x ∈ range S.e.hom := by rw [S.positive]; exact h
    have := M.A.surj
    obtain ⟨w,rfl⟩ := M.A.q.surjective z
    refine ⟨(coprod.inl : M.A.N.Y ⟶ M.A.N.Y ⨿ S.zero.toScheme) w,?_⟩
    rw [← Scheme.Hom.comp_apply,entire,coprod.inl_desc]; rfl
  · refine IsZariskiLocalAtSource.of_openCover (P := @Smooth)
      (coprodOpenCover.{0,0} M.A.N.Y S.zero.toScheme) ?_
    rintro (_ | _)
    · change Smooth (coprod.inl ≫ structureMap S M.A.N.π)
      rw [structureMap,coprod.inl_desc]; infer_instance
    · change Smooth (coprod.inr ≫ structureMap S M.A.N.π)
      rw [structureMap,coprod.inr_desc]; infer_instance
  · apply coprod.hom_ext
    · rw [← Category.assoc,entire,coprod.inl_desc,Category.assoc,S.e.over,structureMap,coprod.inl_desc]
      exact M.A.resolves.over
    · rw [← Category.assoc,entire,coprod.inr_desc,structureMap,coprod.inr_desc]; rfl
  · ext z; exact smooth_invariant I z

end Positive.TheoremSix.Isolated.Strict46
