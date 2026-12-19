import PositiveCornerHorizontal
import PositiveCornerUnique
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option backward.isDefEq.respectTransparency false
variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]

theorem corner_partial (B : Pairing n) (f : (r → ℂ) → Filtration n) (J : Set r)
    (h : ∀ q, ‖q‖ < 1 → (∀ i ∈ J, q i ≠ 0) → B.Positive (f q) ∧ Horizontal f q) :
    ∃ G : (r → ℂ) → Filtration n, ∀ᶠ q in 𝓝 (0 : r → ℂ),
      B.Positive (G q) ∧ Horizontal G q ∧ ((∀ i ∈ J, q i ≠ 0) → f q = G q) := by
  obtain ⟨G,hG⟩ := corner_horizontal B f
    (fun q hq hn => (h q hq (fun i _ => hn i)).1)
    (fun q hq hn => (h q hq (fun i _ => hn i)).2)
  have ds : Dense (Set.univ.pi (fun _ : r => {(0 : ℂ)}ᶜ)) :=
    dense_pi (s := fun _ : r => {(0 : ℂ)}ᶜ) Set.univ (fun _ _ => dense_compl_singleton 0)
  have ho : IsOpen {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} := by
    rw [show {q : r → ℂ | ∀ i ∈ J, q i ≠ 0} = ⋂ i : J, {q : r → ℂ | q i.val ≠ 0}
      by ext; simp]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i.val) continuous_const
  have hs : ∀ᶠ q in 𝓝 (0 : r → ℂ), ‖q‖ < 1 :=
    continuousAt_id.norm.eventually (gt_mem_nhds (by simp))
  refine ⟨G,?_⟩
  filter_upwards [hG,hG.eventually_nhds,hs] with q hq hnear hnorm
  refine ⟨hq.1,hq.2.1,fun hn => ?_⟩
  have hf : ∀ᶠ y in 𝓝 q, B.Positive (f y) ∧ Horizontal f y := by
    filter_upwards [ho.mem_nhds hn,continuousAt_id.norm.eventually
      (gt_mem_nhds hnorm)] with y hy hny
    exact h y hny hy
  exact (corner_agree ds hf (hnear.mono fun _ hy => ⟨hy.1,hy.2.1⟩)
    (hnear.mono fun _ hy hz => hy.2.2 fun i => hz i (Set.mem_univ i))).eq_of_nhds

#print axioms corner_partial
end Positive
