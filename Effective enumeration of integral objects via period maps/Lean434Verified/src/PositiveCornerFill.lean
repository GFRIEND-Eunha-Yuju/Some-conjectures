import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VExtension
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VShift
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VFlag

open Filter Topology
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped Matrix.Norms.Operator
namespace Positive
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 4500
variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]

theorem corner_fill (B : Pairing n) (f : (r → ℂ) → Filtration n)
    (ht : B.Tube (fun _ : r => 1) (f ∘ qexp)) :
    ∃ (G : (r → ℂ) → Filtration n) (R : (r → ℂ) → ℤ → Mat n),
      (∀ p, AnalyticAt ℂ (R · p) 0) ∧
      ∀ᶠ q in 𝓝 (0 : r → ℂ), ProjectsFil (R q) (G q) ∧ B.Positive (G q) ∧
        ((∀ i, q i ≠ 0) → f q = G q) := by
  have hl : B.Logs (fun _ : r => 0) :=
    ⟨fun _ => ⟨1, pow_one _⟩,fun _ _ => Commute.refl _,fun _ => by simp [Pairing.Skew]⟩
  obtain ⟨G,hG,he⟩ := CornerExtension.assemblyStep B (fun _ : r => 0) (f ∘ qexp)
    hl (by simpa using ht)
  have hz (z : r → ℂ) : shift (fun _ : r => (0 : Mat n)) z = 1 := by
    simp [shift,pencil]
  obtain ⟨R,hr,hR⟩ := hG.framed
  obtain ⟨c,hc⟩ := hG.pos
  let z : r → ℂ := fun _ => ((c+1 : ℝ) : ℂ) * Complex.I
  have hh : High c z := fun i => by simp [z]
  have hs : ∀ᶠ q in 𝓝 (0 : r → ℂ), ∀ i, ‖q i‖ ≤ Real.exp (-(2 * Real.pi * (z i).im)) := by
    apply eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.norm.eventually
      (ge_mem_nhds (by simpa using Real.exp_pos (-(2 * Real.pi * (z i).im))))
  obtain ⟨V,hV,hsub⟩ := Filter.mem_comap.mp he
  refine ⟨G,R,hr,?_⟩
  filter_upwards [hR,hs,hV] with q hq hbound hmem
  refine ⟨hq,by simpa only [hz,push_one] using hc z hh q hbound,?_⟩
  intro off
  obtain ⟨w,rfl,_⟩ := exists_qexp off
  have hw : (f ∘ qexp) w = push (shift (fun _ : r => (0 : Mat n)) w) (G (qexp w)) :=
    hsub (show w ∈ qexp ⁻¹' V from hmem)
  simpa only [Function.comp_apply,hz,push_one] using hw

#print axioms corner_fill
end Positive

