import TestComponent52Support
import TestComponent52Surface
import TestSplit52Patch

/-! # The actual positive cover on the given smooth model

Only the original period map is required to have finite fibres.  The same
cover has both the positive target and trivial monodromy on loops inside
sufficiently small neighbourhoods in the given smooth model. -/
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

/-- Local return on every sheet of the specified cover. -/
def Returns (g : T ⟶ O) (τ : A ⟶ O) {ρ : Y ⟶ Sp ℂ}
    (j : T.X ⟶ Y) (wj : j ≫ ρ = T.π) : Prop :=
  ∃ hp : IsCoveringMap (τ.pt : A.ratPt → O.ratPt),
    ∀ y : ρ.An s₀, ∃ V : Set (ρ.An s₀), IsOpen V ∧ y ∈ V ∧
      ∀ {x : T.ratPt} (γ : Path x x), (∀ t, j.an wj (γ t) ∈ V) →
        ∀ z, hp.monodromy (.mk (γ.map (g.continuous_pt s₀))) z = z

/-- The smooth test uses the identity on the whole chosen chart. -/
theorem positive_on_support [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hp : SevenPeriod J) (P : ImmersedPatch J) (hd : topologicalKrullDim P.patch.O.X ≤ 2)
    {ρ : Y ⟶ Sp ℂ} [Smooth ρ] (q : Y ⟶ P.J.obj.X) (wq : q ≫ P.J.obj.π = ρ)
    (j : P.patch.T.X ⟶ Y) (wj : j ≫ ρ = P.patch.T.π) (hj : j ≫ q = P.patch.v.hom) :
    ∃ (A : SchFT ℂ) (τ : A ⟶ P.patch.O), IsFinite τ.hom ∧ Etale τ.hom ∧ Surjective τ.hom ∧
      OpenTarget A ∧ Returns P.patch.g τ j wj := by
  cases hp with
  | resolved hr hi hf ha hl =>
    obtain ⟨A,τ,hf,he,hs,ht,hc,h⟩ := Positive51.positive_sheet dim hr hi hf ha hl P hd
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

#print axioms positive_on_support
end Positive.Whole.Component52
end
