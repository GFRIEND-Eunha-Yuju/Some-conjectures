import TestStrict46Tower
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

variable [IsAffine R.U] [Countable Γ]
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hf : ∀ d, (period ⁻¹' {d}).Finite)
    (ha : ∀ z, period (J.source z) = period (J.target z))
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (f : I.obj ⟶ J.obj) [IsFinite f.hom] (l : B.R ⟶ R.R)
    (hu : l ≫ R.s = B.s ≫ f.hom) (hv : l ≫ R.t = B.t ≫ f.hom)
include hi dim hf ha hl hu hv

/-- Use this very stage, rather than selecting another resolution when the
boundary test succeeds. The first isomorphism is over the original node. -/
theorem Stage.strict [AlgebraicGeometry.IsReduced I.obj.X] (T : Atlas (Sp ℂ))
    (A : Stage I) (ready : A.Ready) :
    ∃ M : Intrinsic I, (∃ e : M.A.N.Y ≅ A.Y, e.hom ≫ A.p = M.A.q) ∧
      Cartesian B M.A.q ∧ Nonempty M.A.Arrows ∧ B.s ⁻¹ᵁ M.A.U = B.t ⁻¹ᵁ M.A.U ∧
      IsOpen M.A.W ∧ Dense M.A.W ∧
      (∀ d, (M.A.W ∩ ((period ∘ f.pt) ∘ M.A.toAtlas) ⁻¹' {d}).Finite ∧
        _root_.IsDiscrete (M.A.W ∩ ((period ∘ f.pt) ∘ M.A.toAtlas) ⁻¹' {d})) ∧
      Dense (interior {y ∈ M.A.W | FullAt D b Γ hΓ ((period ∘ f.pt) ∘ M.A.toAtlas) y}) ∧
      ∀ E : M.A.Arrows, StrictWhole E D b Γ hΓ (period ∘ f.pt) T := by
  obtain ⟨n,V,snc,rangeV⟩ := ready
  have := IsQuasiProjective.locallyOfFiniteType (A.p ≫ I.obj.π)
  have : IsSFT I.obj.π := I.objFT
  have := IsProjective.isProper A.p
  have := QuasiCompact.compactSpace_of_compactSpace (A.p ≫ I.obj.π)
  obtain ⟨m,E,_,h,ir,split⟩ := snc.split
  let N : Resolution.Model (I.obj.π.smoothLocus.ι ≫ I.obj.π) := {
    Y := A.Y, π := A.p ≫ I.obj.π, j := A.j, «over» := by rw [← Category.assoc,A.comm]
    dense := A.dense, n := m, V := E, snc := h, irreducible := ir,
    range := fun y ↦ (rangeV y).trans (split.forall_notMem y) }
  have hp : N.Resolves I.obj.π.smoothLocus.ι I.obj.π A.p := N.resolves_of rfl A.comm A.preimage.le
  let M := ofModel (I := I) hp
  have : IsAffine B.U := isAffine_of_isAffineHom f.hom
  have : IsFinite (SFT.Hom.hom (𝟙 I.obj)) := inferInstanceAs (IsFinite (𝟙 I.obj.X))
  have fin (d) : ((period ∘ f.pt) ⁻¹' {d}).Finite :=
    (hf d).preimage' (f := f.pt) (fun y _ ↦ Set.finite_coe_iff.mp (f.finite_pointsFiber y))
  obtain ⟨F⟩ := M.A.arrows
  have main := fun F ↦ on_model hr hi dim hf ha hl f l hu hv M F T
  obtain ⟨sat,op,dense,rank,_⟩ := main F
  have cart : Cartesian B M.A.q := A.cart
  refine ⟨M,⟨Iso.refl _,Category.id_comp A.p⟩,cart,⟨F⟩,sat,op,dense,(M.A.fibres fin).2.2,rank,?_⟩
  exact fun G ↦ (main G).2.2.2.2.2.resolve_right fun h ↦ h.1.2 cart.source

/-- Unconditional result. Failure would affect every resolution of this
node, and in particular every member of the explicit cartesian tower. -/
theorem node_or_persistent [AlgebraicGeometry.IsReduced I.obj.X] (T : Atlas (Sp ℂ)) :
    letI : IsAffine B.U := isAffine_of_isAffineHom f.hom
    Selected I D b Γ hΓ (period ∘ f.pt) T ∨
      (AllBad I ∧ ∀ n : ℕ, ¬ (Stage.tower I n).Ready) := by
  let : IsAffine B.U := isAffine_of_isAffineHom f.hom
  rcases choose_node hr hi dim hf ha hl f l hu hv T with h | bad
  · exact .inl h
  · exact .inr ⟨bad,fun n ↦ (Stage.tower I n).not_ready bad⟩

end Positive.TheoremSix.Isolated.Strict46
