import TestStrict46Choice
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

/-- The bad branch quantifies over all intrinsic resolutions, not merely
those mapping to a particular choice of an ambient SNC model. -/
def AllBad (I : ComplexAtlas B) : Prop :=
  Nonempty (Intrinsic I) ∧ 1 < topologicalKrullDim B.U ∧ ¬ Smooth I.obj.π ∧
    ∀ M : Intrinsic I, Nonempty M.A.Arrows ∧ ∀ E : M.A.Arrows, Failure E ∧
      ∃ x : (chartObj M.A).ratPt, (endpoints E x).Infinite ∧
        B.s (pullback.fst B.t M.A.q x.val.support) ∉ I.obj.π.smoothLocus ∧
        B.t (pullback.fst B.t M.A.q x.val.support) ∉ I.obj.π.smoothLocus

/-- Selection is independent of the period map, ranks, finite quotients,
ambient model and even of the common resolutions of arrows and pairs. -/
theorem select_model (I : ComplexAtlas B) [IsAffine B.U] [AlgebraicGeometry.IsReduced I.obj.X] :
    (∃ M : Intrinsic I, Nonempty (AtlasAction B M.A.q M.A.N.π)) ∨ AllBad I := by
  classical
  obtain ⟨_,_,N,q,hq,_⟩ := intrinsic_resolution (I := I)
  let M₀ := ofModel (I := I) hq
  by_cases h : ∃ M : Intrinsic I, Nonempty (AtlasAction B M.A.q M.A.N.π)
  · exact .inl h
  have fail (M : Intrinsic I) (E : M.A.Arrows) : Failure E := by
    obtain ⟨Q⟩ := resolve_pairs E
    rcases strict_or_obstruction E Q with ⟨C,_⟩ | bad
    · exact (h ⟨M,⟨C⟩⟩).elim
    · exact ⟨bad,obstruction_dim E bad,fun t _ _ _ ↦ no_cover E (q := t) bad⟩
  obtain ⟨E₀⟩ := M₀.A.arrows
  have bad := fail M₀ E₀
  refine .inr ⟨⟨M₀⟩,bad.2.1,?_,fun M ↦ ⟨M.A.arrows,fun E ↦ ⟨fail M E,singular (fail M E)⟩⟩⟩
  intro sm
  obtain ⟨x,_,hs,_⟩ := singular bad
  rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr sm] at hs
  exact hs trivial

/-- Keep a single choice of intrinsic modification for every resolution
of the arrows. The finite/discrete statement is only over the good open. -/
def Selected (I : ComplexAtlas B) (D : Data W) (b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V)
    (Γ : Subgroup (W ≃ₗ[ℝ] W)) (hΓ : Γ ≤ realIsometries D.Q)
    (p : I.obj.ratPt → Set (D.Domain b)) (T : Atlas (Sp ℂ)) : Prop :=
  ∃ M : Intrinsic I, Nonempty M.A.Arrows ∧ B.s ⁻¹ᵁ M.A.U = B.t ⁻¹ᵁ M.A.U ∧
    IsOpen M.A.W ∧ Dense M.A.W ∧
    (∀ d, (M.A.W ∩ (p ∘ M.A.toAtlas) ⁻¹' {d}).Finite ∧
      _root_.IsDiscrete (M.A.W ∩ (p ∘ M.A.toAtlas) ⁻¹' {d})) ∧
    Dense (interior {y ∈ M.A.W | FullAt D b Γ hΓ (p ∘ M.A.toAtlas) y}) ∧
    ∀ E : M.A.Arrows, StrictWhole E D b Γ hΓ p T

variable [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom)
include hi dim hf ha hl hu hv

theorem choose_node [AlgebraicGeometry.IsReduced I.obj.X] (T : Atlas (Sp ℂ)) :
    Selected I D b Γ hΓ (period ∘ f.pt) T ∨ AllBad I := by
  have : IsAffine B.U := isAffine_of_isAffineHom f.hom
  rcases select_model I with ⟨M,⟨C⟩⟩ | bad
  · have : IsFinite (SFT.Hom.hom (𝟙 I.obj)) := inferInstanceAs (IsFinite (𝟙 I.obj.X))
    have fin (d) : ((period ∘ f.pt) ⁻¹' {d}).Finite :=
      (hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))
    obtain ⟨E⟩ := M.A.arrows
    have main := fun E ↦ on_model hr hi dim hf ha hl f l hu hv M E T
    obtain ⟨sat,op,dense,rank,_⟩ := main E
    refine .inl ⟨M,⟨E⟩,sat,op,dense,(M.A.fibres fin).2.2,rank,?_⟩
    intro F
    exact (main F).2.2.2.2.2.resolve_right fun h ↦ h.1.2 ⟨C.act,C.source⟩
  · exact .inr bad

/-- Split variant with the identity summand of Frame45. -/
theorem choose_split [AlgebraicGeometry.IsReduced I.obj.X] :
    ∃ S : Split I, Pure.AfterResolution D b Γ hΓ (period ∘ (S.zeroInc ≫ f).pt) ∧
      (Selected S.complex D b Γ hΓ (period ∘ (S.inc ≫ f).pt) (zeroAtlas S) ∨ AllBad S.complex) := by
  obtain ⟨S⟩ := split_exists I
  have : AlgebraicGeometry.IsReduced S.complex.obj.X := Smooth.isReduced S.e.hom
  have : IsFinite (S.inc ≫ f).hom := inferInstanceAs (IsFinite (S.e.hom ≫ f.hom))
  obtain ⟨us,ut⟩ := S.restrict_squares f l hu hv
  refine ⟨S,?_,choose_node hr hi dim hf ha hl (S.inc ≫ f) (S.arrow ≫ l) us ut (zeroAtlas S)⟩
  have := S.zero_smooth
  have eq : (S.zeroInc ≫ f).pt = f.pt ∘ S.zero.ι.an (s := s₀) (show S.zero.ι ≫ I.obj.π = S.zero.ι ≫ I.obj.π from rfl) := by
    funext x; exact Subtype.ext (Scheme.pt.pt_comp _ _ _)
  rw [eq,← Function.comp_assoc]
  exact pure_on_node_test dim hr hi hl f S.zero.ι rfl

end Positive.TheoremSix.Isolated.Strict46
