import TestStrict46Geometry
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
open OAI.NumberTheory.Vojta.Geometry
variable {B : Atlas (Sp ℂ)} {I : ComplexAtlas B} {S : Split I} {M : Intrinsic S.complex}

/-- The good locus is also dense on the entire source. Surjectivity and
an isomorphism over a dense open of the base alone would not imply this. -/
theorem Geometry.dense_upstairs (g : Geometry S M) :
    Dense (entire S M.A.q ⁻¹' (I.obj.π.smoothLocus : Set B.U)) := by
  let a := entire S M.A.q
  let U := I.obj.π.smoothLocus
  let i : M.A.N.Y ⟶ M.A.N.Y ⨿ S.zero.toScheme := coprod.inl
  let j : S.zero.toScheme ⟶ M.A.N.Y ⨿ S.zero.toScheme := coprod.inr
  have pos : i '' range M.A.N.j ⊆ a ⁻¹' (U : Set B.U) := by
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    change ((M.A.N.j ≫ i) ≫ a) z ∈ I.obj.π.smoothLocus
    rw [Category.assoc,show i ≫ a = M.A.q ≫ S.e.hom from coprod.inl_desc ..,
      ← Category.assoc,M.A.resolves.comm,Scheme.Hom.comp_apply,smooth_at_image,S.e.over]
    have hz : M.A.U.ι z ∈ S.complex.obj.π.smoothLocus := by rw [← M.regular]; exact z.property
    exact ⟨S.complex.obj.π.fpAt _,hz⟩
  have sm := g.smooth
  have sz : Smooth (S.zero.ι ≫ I.obj.π) := by
    rw [← show j ≫ structureMap S M.A.N.π = S.zero.ι ≫ I.obj.π from coprod.inr_desc ..]
    infer_instance
  intro x
  by_cases hx : x ∈ range i
  · obtain ⟨y,rfl⟩ := hx
    exact closure_mono pos (mem_closure_image i.continuous.continuousAt (M.A.N.dense y))
  · have h : x ∈ range j := by
      rw [← (isCompl_range_inl_inr M.A.N.Y S.zero.toScheme).compl_eq]; exact hx
    obtain ⟨y,rfl⟩ := h
    apply subset_closure
    change (j ≫ a) y ∈ I.obj.π.smoothLocus
    rw [show j ≫ a = S.zero.ι from coprod.inr_desc ..,smooth_at_image]
    exact (S.zero.ι ≫ I.obj.π).smoothAt y

/-- Uniqueness for the source leg on an open family of targets, not just
for actions. No compatibility with an auxiliary arrow resolution is assumed. -/
theorem Geometry.rigid (g : Geometry S M) {T : Scheme.{0}} [AlgebraicGeometry.IsReduced T]
    (r : T ⟶ B.R) (t : T ⟶ M.A.N.Y ⨿ S.zero.toScheme) (ht : IsOpenMap t)
    (w : r ≫ B.t = t ≫ entire S M.A.q)
    {x y : T ⟶ M.A.N.Y ⨿ S.zero.toScheme}
    (hx : x ≫ entire S M.A.q = r ≫ B.s) (hy : y ≫ entire S M.A.q = r ≫ B.s) : x = y := by
  let a := entire S M.A.q
  let U := I.obj.π.smoothLocus
  let V := (r ≫ B.s) ⁻¹ᵁ U
  have e : V = t ⁻¹ᵁ (a ⁻¹ᵁ U) := by
    change r ⁻¹ᵁ (B.s ⁻¹ᵁ I.obj.π.smoothLocus) = (t ≫ entire S M.A.q) ⁻¹ᵁ U
    rw [g.sat,← w]; rfl
  have : IsDominant V.ι := by
    constructor
    rw [DenseRange,V.range_ι,e]
    have hd := Dense.preimage g.dense_upstairs ht
    exact hd
  have := g.proj
  have := IsProjective.isProper a
  have := g.iso
  apply ext_of_isDominant_of_isSeparated a (hx.trans hy.symm) V.ι
  apply unique_over_open (sectionOver_cartesian a U) (i := (r ≫ B.s) ∣_ U)
  · rw [Category.assoc,hx]; exact (isPullback_morphismRestrict (r ≫ B.s) U).w.symm
  · rw [Category.assoc,hy]; exact (isPullback_morphismRestrict (r ≫ B.s) U).w.symm

/-- Every étale cover with a source map over the base necessarily carries
its target to the prescribed source on the modification. -/
theorem Geometry.cover_forced (g : Geometry S M)
    (G : AtlasAction B (entire S M.A.q) (structureMap S M.A.N.π))
    {Y : Scheme.{0}} (q : Y ⟶ M.A.N.Y ⨿ S.zero.toScheme) [Etale q]
    (u : pullback B.t (q ≫ entire S M.A.q) ⟶ Y)
    (hu : u ≫ q ≫ entire S M.A.q = pullback.fst B.t (q ≫ entire S M.A.q) ≫ B.s) :
    u ≫ q = down B.t (entire S M.A.q) q ≫ G.act := by
  let z := pullback.snd B.t (q ≫ entire S M.A.q)
  have := g.smooth
  have := Smooth.isReduced ((z ≫ q) ≫ structureMap S M.A.N.π)
  apply g.rigid (pullback.fst B.t (q ≫ entire S M.A.q)) (z ≫ q) (z ≫ q).isOpenMap
  · rw [pullback.condition,Category.assoc]
  · rw [Category.assoc]; exact hu
  · rw [Category.assoc,G.source,pullback.lift_fst_assoc]

theorem Geometry.source_unique (g : Geometry S M)
    (G : AtlasAction B (entire S M.A.q) (structureMap S M.A.N.π))
    (u : pullback B.t (entire S M.A.q) ⟶ M.A.N.Y ⨿ S.zero.toScheme)
    (hu : u ≫ entire S M.A.q = pullback.fst B.t (entire S M.A.q) ≫ B.s) : u = G.act := by
  have := g.smooth
  have := Smooth.isReduced (pullback.snd B.t (entire S M.A.q) ≫ structureMap S M.A.N.π)
  exact g.rigid _ _ (pullback.snd B.t (entire S M.A.q)).isOpenMap pullback.condition hu G.source

end Positive.TheoremSix.Isolated.Strict46
