import PositiveCornerGlue
import PositiveCornerPartial
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6000
variable {r n E : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem corner_atlas (B : Pairing n) (f : E → Filtration n) {S U : Set E}
    (hu : IsOpen U) (hs : U ⊆ closure S)
    (hf : ∀ y ∈ S, B.Positive (f y) ∧ Horizontal f y)
    (chart : ∀ x ∈ U, ∃ (J : Set r) (a : (r → ℂ) → E) (b : E → (r → ℂ)),
      b x = 0 ∧ (∀ᶠ y in 𝓝 x, AnalyticAt ℂ b y ∧ a (b y) = y ∧
        (y ∈ S → ∀ i ∈ J, b y i ≠ 0)) ∧
      ∀ q, ‖q‖ < 1 → (∀ i ∈ J, q i ≠ 0) → AnalyticAt ℂ a q ∧ a q ∈ S) :
    ∃ G : E → Filtration n, ∀ x ∈ U, B.Positive (G x) ∧ Horizontal G x ∧
      (x ∈ S → f x = G x) ∧
      ∀ g : E → Filtration n, (∀ᶠ y in 𝓝 x, B.Positive (g y) ∧ Horizontal g y ∧
        (y ∈ S → f y = g y)) → G =ᶠ[𝓝 x] g := by
  apply corner_glue B f hu hs
  intro x hx
  obtain ⟨J,a,b,hx0,hb,ha⟩ := chart x hx
  obtain ⟨G,hG⟩ := corner_partial B (fun q => f (a q)) J (by
    intro q hq hn
    obtain ⟨hqa,hqs⟩ := ha q hq hn
    exact ⟨(hf _ hqs).1,(hf _ hqs).2.comp hqa⟩)
  have ht : Tendsto b (𝓝 x) (𝓝 0) := hx0 ▸ hb.self_of_nhds.1.continuousAt.tendsto
  refine ⟨fun y => G (b y),?_⟩
  filter_upwards [hb,ht.eventually hG] with y hy hg
  refine ⟨hg.1,hg.2.1.comp hy.1,fun h => ?_⟩
  exact (congrArg f hy.2.1.symm).trans (hg.2.2 (hy.2.2 h))

#print axioms corner_atlas
end Positive
