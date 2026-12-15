import PositiveRETNormalMaps
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart

open Filter Topology OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS

namespace Positive
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

abbrev FlagProbe (M : Model V) := Flag M × StrongDual ℂ (M.steps → Op V)

def flagProbe (i : FlagProbe M) (F : Flag M) : ℂ := i.2 (i.1.chart F)

def flagDomain (i : FlagProbe M) : Set (Flag M) := i.1.hood

instance flagPlots : Plots (Flag M) :=
  Plots.initial (T := fun _ : FlagProbe M => ℂ) flagProbe flagDomain

theorem flag_probe_hol (i : FlagProbe M) {F : Flag M} (h : F ∈ i.1.hood) :
    HolAt (flagProbe i) F :=
  regOn_initial (T := fun _ : FlagProbe M => ℂ) (k := .hol)
    flagProbe flagDomain i i.1.open_hood
    (i.2.continuous.comp_continuousOn i.1.continuousOn_chart) h

theorem flag_locallyHolSeparated (M : Model V) : LocallyHolSeparated (Flag M) := by
  intro B
  refine ⟨B.hood, B.hood_mem_nhds, ?_⟩
  intro F hF G hG h
  apply B.chart_injOn hF hG
  rw [SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)]
  intro p
  exact h (flagProbe (B, p)) (fun _ hy => flag_probe_hol (B, p) hy)

theorem flag_horizontal_hol {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [Plots E] [IsHolModel E] {F : E → Flag M} {a : E}
    (h : ∀ᶠ x in 𝓝 a, Horizontal (fun z => (F z).fil) x) : HolAt F a := by
  apply regAt_initial (T := fun _ : FlagProbe M => ℂ) (k := .hol)
    flagProbe flagDomain
  filter_upwards [h] with x hx
  refine ⟨Horizontal.continuousAt (F := F) hx, ?_⟩
  intro i hi
  exact holAt_of_analyticAt ((i.2.analyticAt _).comp
    (Horizontal.analyticAt_chart (F := F) (B := i.1) hx hi))

#print axioms flag_locallyHolSeparated
#print axioms flag_horizontal_hol
end
end Positive
