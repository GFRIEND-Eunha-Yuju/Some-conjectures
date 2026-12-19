import TestStrict46Intrinsic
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
    {period : J.obj.ratPt → Set (D.Domain b)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}

/-- The intrinsic regular open is saturated; the failure, if any, has
source AND target over singular points of the node itself. -/
theorem singular {M : Intrinsic I} {E : M.A.Arrows} (bad : Failure E) :
    ∃ x : (chartObj M.A).ratPt, (endpoints E x).Infinite ∧
      B.s (pullback.fst B.t M.A.q x.val.support) ∉ I.obj.π.smoothLocus ∧
      B.t (pullback.fst B.t M.A.q x.val.support) ∉ I.obj.π.smoothLocus := by
  obtain ⟨x,h,_,_,_,_,inf⟩ := bad.1.1
  have hs : B.s (pullback.fst B.t M.A.q x.val.support) ∉ I.obj.π.smoothLocus := by
    have e : ((chartSource M.A).pt x).val.support = B.s (pullback.fst B.t M.A.q x.val.support) :=
      Scheme.pt.support_pt (chartSource M.A).hom x.val
    change ((chartSource M.A).pt x).val.support ∉ range M.A.U.ι at h
    rw [M.A.U.range_ι,e] at h
    exact fun k ↦ h ((congrArg (fun U : I.obj.X.Opens ↦ B.s (pullback.fst B.t M.A.q x.val.support) ∈ U) M.regular).mpr k)
  exact ⟨x,inf,hs,mt (smooth_invariant I _).mpr hs⟩

/-- Original input, but all choices of intrinsic node model and all
resolutions of its arrows. `f` need only be finite, not étale. -/
theorem on_model [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom)
    (M : Intrinsic I) (E : M.A.Arrows) (T : Atlas (Sp ℂ)) :
    B.s ⁻¹ᵁ M.A.U = B.t ⁻¹ᵁ M.A.U ∧ IsOpen M.A.W ∧ Dense M.A.W ∧
    Dense (interior {y ∈ M.A.W | FullAt D b Γ hΓ ((period ∘ f.pt) ∘ M.A.toAtlas) y}) ∧
    Whole45 E D b Γ hΓ (period ∘ f.pt) T ∧
    (StrictWhole E D b Γ hΓ (period ∘ f.pt) T ∨ Failure E) := by
  have : IsAffine B.U := isAffine_of_isAffineHom f.hom
  have : IsFinite (SFT.Hom.hom (𝟙 I.obj)) := inferInstanceAs (IsFinite (𝟙 I.obj.X))
  obtain ⟨pure,op,dense,_,rank⟩ := rank_on_node_resolution (I := I) dim hr hi hf hl f M.A.resolves M.A.dense
  have eq : M.A.toAtlas = M.A.q.an (s := s₀) M.A.resolves.over := by
    funext x; exact SFT.pt_id _
  have fin (d) : ((period ∘ f.pt) ⁻¹' {d}).Finite :=
    (hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))
  have ar (z) : (period ∘ f.pt) (I.source z) = (period ∘ f.pt) (I.target z) := by
    obtain ⟨u,hs,ht⟩ := arrows_of_squares I J f l hu hv z
    exact congrArg period hs.symm |>.trans ((ha u).trans (congrArg period ht))
  rw [← eq] at pure rank
  have gl := E.global_of_flags (period := period ∘ f.pt) (hΓ := hΓ) (𝟙 B.R)
    (by rw [SFT.id_hom,Category.id_comp,Category.comp_id])
    (by rw [SFT.id_hom,Category.id_comp,Category.comp_id]) ar pure.flags
  have h := whole45 E fin gl T
  refine ⟨?_,op,dense,rank,h,from_whole45 E h⟩
  rw [M.regular]; ext z; exact smooth_invariant I z

end Positive.TheoremSix.Isolated.Strict46
