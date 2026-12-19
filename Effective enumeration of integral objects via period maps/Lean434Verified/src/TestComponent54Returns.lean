import TestComponent54Choice

/-! # Restricting the return neighbourhood from a smooth ambient test
The node modification may be singular. The comparison only has to agree
on the window, before taking the closure. -/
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
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {Y N : Scheme.{0}}

theorem returns_from_ambient [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (P : ImmersedPatch J)
    {ρ : Y ⟶ Sp ℂ} (j : P.patch.T.X ⟶ Y) (wj : j ≫ ρ = P.patch.T.π)
    {π : N ⟶ Sp ℂ} [Smooth π] (q : N ⟶ J.obj.X) (wq : q ≫ J.obj.π = π)
    (m : Y ⟶ N) (wm : m ≫ π = ρ) (h : j ≫ m ≫ q = (P.patch.v ≫ P.f).hom) :
    (2 < topologicalKrullDim P.patch.O.X ∧ PatchObstruction P) ∨
    ∃ (A : SchFT ℂ) (τ : A ⟶ P.patch.O), IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧
      OpenTarget A ∧ Returns P.patch.g τ j wj := by
  cases hp with
  | resolved hr hi hf ha hl =>
    rcases Positive51.ambient_sheet_or_failure dim hr hi hf ha hl P with ⟨hd,fail⟩ | ⟨A,τ,hf,he,hs,ht,hc,g⟩
    · exact Or.inl ⟨hd,.resolved hr hi hf ha hl fail⟩
    right
    refine ⟨A,τ,hf,he,hs,ht,hc,?_⟩
    have ho : IsOpenImmersion (𝟙 P.patch.T : P.patch.T ⟶ P.patch.T).hom := by
      change IsOpenImmersion (𝟙 P.patch.T.X); infer_instance
    have eq : (j ≫ m) ≫ q = (𝟙 P.patch.T ≫ P.patch.v ≫ P.f).hom := by
      rw [Category.assoc,Category.id_comp,h]
    have w : (j ≫ m) ≫ π = P.patch.T.π := by rw [Category.assoc,wm,wj]
    intro y
    obtain ⟨V,hV,hy,ret⟩ := g q wq (𝟙 P.patch.T) (j ≫ m) w eq (m.an wm y)
    refine ⟨m.an wm ⁻¹' V,hV.preimage (m.continuous_an wm),hy,?_⟩
    intro x γ loop
    apply ret γ
    intro t
    refine ⟨γ t,by simp,?_⟩
    have e : (j ≫ m).an (s := s₀) w (γ t) = m.an wm (j.an wj (γ t)) :=
      Subtype.ext (Scheme.pt.pt_comp _ _ _)
    rw [e]
    exact loop t

#print axioms returns_from_ambient
end Positive.Whole.Component52
end
