import TestComponent53

/-! # Relating a failed window to the actual period map and the support of the smooth test -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Q478.Res Q478.Res.Glue Q478.Cover
open Positive Positive.Active Positive.Whole Positive.PathGeneration Positive.Whole.Seven44
open Positive.TheoremSix.Isolated HypothesisCut
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Component52
open Normal46 AtlasAction.ArithmeticStage
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {S X M Y : Scheme.{0}} {D : Atlas S} {b : Sp ℂ ⟶ S}
  {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {T O A : SchFT ℂ}
  {π : X ⟶ Sp ℂ} {a : X ⟶ D.U} {p : M ⟶ X}

open Positive.TheoremSix FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading SelectedFrame.Restriction
open scoped TensorProduct

inductive PatchObstruction (P : ImmersedPatch J) : Prop where
  | resolved {U₀ : Scheme.{0}} {i : U₀ ⟶ J.reduced.obj.X} [IsOpenImmersion i]
      {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}
      {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
      {W : Type} [AddCommGroup W] [Module ℝ W] {H : Data W}
      {β : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
      {hΓ : Γ ≤ realIsometries H.Q} {period : J.obj.ratPt → Set (H.Domain β)}
      (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
      (hf : ∀ c, (period ⁻¹' {c}).Finite)
      (ha : ∀ u, period (J.source u) = period (J.target u))
      (hl : Pure.AfterResolution H β Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
      (failure : Positive51.WindowFailure P hΓ period)

theorem PatchObstruction.higher {P : ImmersedPatch J} (h : PatchObstruction P) :
    HigherMovingSeparation := by
  cases h with
  | resolved _ _ _ _ _ failure => exact failure.higher

/-- The smooth test uses the identity on the whole chosen chart. -/
theorem support_or_failure [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (P : ImmersedPatch J)
    {ρ : Y ⟶ Sp ℂ} [Smooth ρ] (q : Y ⟶ P.J.obj.X) (wq : q ≫ P.J.obj.π = ρ)
    (j : P.patch.T.X ⟶ Y) (wj : j ≫ ρ = P.patch.T.π) (hj : j ≫ q = P.patch.v.hom) :
    PatchObstruction P ∨
    ∃ (A : SchFT ℂ) (τ : A ⟶ P.patch.O), IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧
      OpenTarget A ∧ Returns P.patch.g τ j wj := by
  cases hp with
  | resolved hr hi hf ha hl =>
    rcases Positive51.sheet_or_window_failure dim hr hi hf ha hl P with fail | ⟨A,τ,hf,he,hs,ht,hc,h⟩
    · exact Or.inl (.resolved hr hi hf ha hl fail)
    right
    refine ⟨A,τ,hf,he,hs,ht,hc,?_⟩
    have ho : IsOpenImmersion (𝟙 P.patch.T : P.patch.T ⟶ P.patch.T).hom := by
      change IsOpenImmersion (𝟙 P.patch.T.X); infer_instance
    have eq : j ≫ q = (𝟙 P.patch.T ≫ P.patch.v).hom := by rw [Category.id_comp,hj]
    intro y
    obtain ⟨V,hV,hy,ret⟩ := h q wq (𝟙 P.patch.T) j wj eq y
    refine ⟨V,hV,hy,?_⟩
    intro x γ loop
    apply ret γ
    exact fun t ↦ ⟨γ t,by simp,loop t⟩

#print axioms PatchObstruction.higher
#print axioms support_or_failure
end Positive.Whole.Component52
end
