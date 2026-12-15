import PositiveCornerLift
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSEnergy

open OAI.NumberTheory.Transcendence.MumfordTate
open Spec H.VHS Matrix Filter Topology
open scoped Matrix.Norms.Operator

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5500
noncomputable section

variable {n E : Type} [Fintype n] [DecidableEq n]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : E → Filtration n} {x : E} {R : E → ℤ → Mat n}

theorem corner_section_lowers {B : Pairing n}
    (hp : ∀ᶠ y in 𝓝 x, B.Positive (F y)) (hh : Horizontal F x)
    {p : ℤ} {t : E → (n → ℂ)} (ht : IsSection F x p t) (d : E) :
    fderiv ℂ t x d ∈ F x (p - 1) := by
  classical
  let a := fun y => if h : B.Positive (F y) then h.flag else hp.self_of_nhds.flag
  have he : F =ᶠ[𝓝 x] (fun y => (a y).fil) := by
    filter_upwards [hp] with y hy
    unfold a
    rw [dite_eq_left hy]
    rfl
  have h := hh.congr he
  have hu := ht.congr he
  have hood : a x ∈ (a x).hood := mem_of_mem_nhds (a x).hood_mem_nhds
  have m := h.fderiv_graph_mem hood p (t x) d
  rw [← h.fderiv_graph_apply hood, h.fderiv_graph_of_section hood hu d _ rfl] at m
  rw [he.eq_of_nhds, ← sub_add_cancel (fderiv ℂ t x d) ((a x).graph (a x) p (fderiv ℂ t x d))]
  exact add_mem m ((a x).pos.anti (show p-1 ≤ p by omega) ((a x).graph_mem ..))

theorem corner_lift_dense {B : Pairing n} (ha : ∀ p, AnalyticAt ℂ (R · p) x)
    (hp : ∀ᶠ y in 𝓝 x, ProjectsFil (R y) (F y))
    {S : Set E} (hx : x ∈ closure S)
    (hpos : ∀ᶠ y in 𝓝 x, B.Positive (F y)) (hh : ∀ y ∈ S, Horizontal F y)
    (p : ℤ) (v : n → ℂ) (hv : v ∈ F x p) :
    ∃ s, IsSection F x p s ∧ s x = v ∧ ∀ a, fderiv ℂ s x a ∈ F x (p - 1) := by
  obtain ⟨V, hV, ho, hmem⟩ := mem_nhds_iff.mp hpos
  have hcl : x ∈ closure (S ∩ V) := by
    apply mem_closure_iff.mpr
    intro W hw hxw
    obtain ⟨y, ⟨hy, hyv⟩, hys⟩ := mem_closure_iff.mp hx (W ∩ V) (hw.inter ho) ⟨hxw, hmem⟩
    exact ⟨y, hy, hys, hyv⟩
  refine corner_lift_of_lowers ha hp hcl ?_ p v hv
  intro y hy _ _ ht d
  exact corner_section_lowers (B := B) (mem_of_superset (ho.mem_nhds hy.2) hV) (hh y hy.1) ht d

end
end Positive

#print axioms Positive.corner_lift_dense

