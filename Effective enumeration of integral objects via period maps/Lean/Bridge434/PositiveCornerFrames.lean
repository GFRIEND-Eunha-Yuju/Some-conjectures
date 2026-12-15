import PositiveCornerFill
open Filter Topology Matrix
open OAI.NumberTheory.Transcendence.MumfordTate.Spec
open scoped Matrix.Norms.Operator
namespace Positive
set_option maxHeartbeats 2500000
variable {r n : Type} [DecidableEq r] [Fintype r] [DecidableEq n] [Fintype n]

theorem corner_frames (B : Pairing n) (G : (r → ℂ) → Filtration n)
    (R : (r → ℂ) → ℤ → Mat n) (hr : ∀ p, AnalyticAt ℂ (R · p) 0)
    (h : ∀ᶠ q in 𝓝 (0 : r → ℂ), ProjectsFil (R q) (G q) ∧ B.Positive (G q)) :
    ∀ᶠ q in 𝓝 (0 : r → ℂ), ∀ p, AnalyticAt ℂ (R · p) q := by
  have hf : ∀ᶠ q in 𝓝 (0 : r → ℂ), ∀ p ∈ B.steps, AnalyticAt ℂ (R · p) q := by
    exact (eventually_all_finite B.steps.finite_toSet).mpr fun p _ => (hr p).eventually_analyticAt
  filter_upwards [hf,h.eventually_nhds] with q hq hh
  intro p
  by_cases hp : p ∈ B.steps
  · exact hq p hp
  change p ∉ Finset.Icc B.model.lo B.model.hi at hp
  rw [Finset.mem_Icc] at hp
  by_cases hl : p < B.model.lo
  · have e : (fun y => R y p) =ᶠ[𝓝 q] (fun _ => (1 : Mat n)) := by
      filter_upwards [hh] with y hy
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [one_mulVec]
      apply (hy.1 p).fix
      apply hy.2.anti hl.le
      rw [hy.2.top]
      trivial
    exact analyticAt_const.congr e.symm
  · have hu : B.model.hi + 1 ≤ p := by omega
    have e : (fun y => R y p) =ᶠ[𝓝 q] (fun _ => (0 : Mat n)) := by
      filter_upwards [hh] with y hy
      apply Matrix.ext_of_mulVec_single
      intro i
      rw [zero_mulVec]
      have he := hy.2.anti hu ((hy.1 p).mem (Pi.single i 1))
      rw [hy.2.bot] at he
      exact he
    exact analyticAt_const.congr e.symm

#print axioms corner_frames
end Positive

