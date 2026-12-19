import TestSeven54Witness

/-! # Reading Siegel coordinates from a holomorphic pure flag
Work on the intrinsic analytic source, including at a singular point. The
Cramer formulas of `PeriodComparison` are used on the target graph chart;
they are not applied to the source as if it were a normed vector space. -/
noncomputable section
namespace Q478.TheoremSeven.Seven54
open Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Twelve.LegendreProduct PolarizedOrbit Positive.PathGeneration
open private analytic_det analytic_cramer frame_formula from PeriodComparison
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 6500

variable {n : ℕ} {T : Type} [TopologicalSpace T] [Plots T] {x : T}

/-- The lower block of the transported columns is the identity at the base
point. Invert it only locally, with no choice of a splitting of the lift. -/
theorem matrix_hol {F : T → PeriodDomain n}
    (hf : HolAt (fun t ↦ toPure (F t)) x) (i j : Fin n) :
    HolAt (fun t ↦ matrix (F t) i j) x := by
  let M := (weightOne n).model (complexify n)
  let r : M.steps := ⟨1, show (1 : ℤ) ∈ Finset.Icc 0 1 by decide⟩
  let B : Flag M := (toPure (F x)).val
  let G : T → Flag M := fun t ↦ (toPure (F t)).val
  let H := M.steps → Op (Space n)
  let u : H := B.chart B
  let s (k : Fin n) (X : H) := X r (column (F x) k)
  let A : H → Matrix (Fin n) (Fin n) ℂ := fun X ↦ Matrix.of fun a k ↦ (s k X a).2
  have hs (k : Fin n) : AnalyticAt ℂ (s k) u := by
    let ev := ContinuousLinearMap.apply ℂ (Space n) (column (F x) k)
    exact (ev.comp (ContinuousLinearMap.proj r : H →L[ℂ] Op (Space n))).analyticAt _
  have hsa (k a : Fin n) : AnalyticAt ℂ (fun X ↦ s k X a) u :=
    ((ContinuousLinearMap.proj a : Space n →L[ℂ] ℂ × ℂ).analyticAt _).comp (hs k)
  have hA (a k : Fin n) : AnalyticAt ℂ (fun X ↦ A X a k) u :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt _).comp (hsa k a)
  have he (k : Fin n) : s k u = column (F x) k := by
    change B.graph B 1 (column (F x) k) = _
    rw [Flag.graph_self]
    exact B.P_eq (column_mem (F x) k)
  have hx : A u = 1 := by ext a k; simp [A, he, column_snd, Matrix.one_apply]
  have hn : (A u).det ≠ 0 := by simp [hx]
  have hb : AnalyticAt ℂ (fun X ↦ ∑ k, (A X).cramer (Pi.single j 1) k * (s k X i).1) u :=
    Finset.analyticAt_fun_sum _ fun k _ ↦ (analytic_cramer hA _ k).fun_mul
      (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt _).comp (hsa k i))
  have hg : HolAt G x := hf.subtype_val
  have hdet := (holAt_flag_chart_comp B.mem_hood (analytic_det hA)).comp (f := G) hg
  apply ((holAt_flag_chart_comp B.mem_hood (hb.div (analytic_det hA) hn)).comp (f := G) hg).congr
  filter_upwards [hdet.continuousAt.eventually_ne hn] with t ht
  let X := B.chart (G t)
  have hm (k : Fin n) : s k X ∈ (F t).val 1 := B.graph_mem (G t) 1 (column (F x) k)
  have h' := congrArg Prod.fst (congrFun (frame_formula (F t) (fun k ↦ s k X) hm
    (A X) (fun _ _ ↦ rfl) j) i)
  simp only [Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, Prod.smul_fst, smul_eq_mul] at h'
  change (A X).det ≠ 0 at ht
  change (∑ k, (A X).cramer (Pi.single j 1) k * (s k X i).1) / (A X).det = _
  rw [h', mul_div_cancel_left₀ _ ht]
  rfl

end Q478.TheoremSeven.Seven54
end
