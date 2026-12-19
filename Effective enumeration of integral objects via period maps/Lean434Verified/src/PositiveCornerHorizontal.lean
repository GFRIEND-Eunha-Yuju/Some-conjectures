import PositiveCornerFrames
import PositiveCornerRank
import PositiveCornerTube
import PositiveCornerLift
open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped Matrix.Norms.Operator
namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]

theorem corner_horizontal (B : Pairing n) (f : (r → ℂ) → Filtration n)
    (hp : ∀ q, ‖q‖ < 1 → (∀ i, q i ≠ 0) → B.Positive (f q))
    (hh : ∀ q, ‖q‖ < 1 → (∀ i, q i ≠ 0) → Horizontal f q) :
    ∃ G : (r → ℂ) → Filtration n, ∀ᶠ q in 𝓝 (0 : r → ℂ),
      B.Positive (G q) ∧ Horizontal G q ∧ ((∀ i, q i ≠ 0) → f q = G q) := by
  obtain ⟨G,R,hr,he⟩ := corner_fill B f (corner_tube B f hp hh)
  have h : ∀ᶠ q in 𝓝 (0 : r → ℂ), ProjectsFil (R q) (G q) ∧ B.Positive (G q) :=
    he.mono fun _ a => ⟨a.1,a.2.1⟩
  let S := {q : r → ℂ | ∀ i, q i ≠ 0}
  have ds : Dense S := by
    have hd : Dense (Set.univ.pi (fun _ : r => {(0 : ℂ)}ᶜ)) := dense_pi (s := fun _ : r => {(0 : ℂ)}ᶜ) Set.univ (fun _ _ => dense_compl_singleton 0)
    apply Dense.mono _ hd
    intro q hq i
    exact hq i (Set.mem_univ i)
  have os : IsOpen S := by
    rw [show S = ⋂ i : r, {q : r → ℂ | q i ≠ 0} by ext; simp [S]]
    exact isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const
  obtain ⟨U,hU,ou,h0⟩ := mem_nhds_iff.mp
    (he.and (show ∀ᶠ q in 𝓝 (0 : r → ℂ), ‖q‖ < 1 from
      continuousAt_id.norm.eventually (gt_mem_nhds (by simp))))
  have hu : ∀ y ∈ U ∩ S, Horizontal G y := by
    intro y hy
    apply (hh y (hU hy.1).2 hy.2).congr
    filter_upwards [(ou.inter os).mem_nhds hy] with z hz
    exact (hU hz.1).1.2.2 hz.2
  refine ⟨G,?_⟩
  filter_upwards [corner_frames B G R hr h,corner_rank B hr h,ou.mem_nhds h0,
    h.eventually_nhds] with x ha hrank hx hnear
  have hc : x ∈ closure (U ∩ S) := by
    apply mem_closure_iff.mpr
    intro V hv hxv
    obtain ⟨z,hz,hs⟩ := ds.inter_open_nonempty (V ∩ U) (hv.inter ou) ⟨x,hxv,hx⟩
    exact ⟨z,hz.1,hz.2,hs⟩
  exact ⟨(hU hx).1.2.1,⟨hrank,corner_lift ha (hnear.mono fun _ hy => hy.1)
    (ou.inter os) hc (fun _ hy => (hU hy.1).1.2.1) hu⟩,(hU hx).1.2.2⟩

#print axioms corner_horizontal
end Positive

