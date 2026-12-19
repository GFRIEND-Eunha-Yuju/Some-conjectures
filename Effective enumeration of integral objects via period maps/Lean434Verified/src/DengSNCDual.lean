import DengSNC
import DengDualFrame

/-! # Dual-frame reconstruction across a simple normal crossing in Deng (6.3)

Only the coefficients on the complement are assumed analytic. Their growth exponents
can differ. The metric is measured after a fibrewise linear map, but reconstruction
and uniqueness concern the original section. No boundary metric is used.
-/
noncomputable section
open Filter Topology
open OAI.NumberTheory.Transcendence.Analytic
namespace Positive.Active.Deng

variable {ι X : Type*} [Fintype ι] {l : Filter X}
  {V : X → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {dual : ι → (p : X) → V p →L[ℂ] ℂ}
  {G : X → Type*} [∀ p, AddCommMonoid (G p)] [∀ p, Module ℂ (G p)]
  {m : (p : X) → G p →ₗ[ℂ] V p} {σ : (p : X) → G p} {v : ι → (p : X) → G p}

section Frame

private theorem measure_expansion {u : ι → X → ℂ}
    (he : ∀ᶠ p in l, σ p = ∑ j, u j p • v j p) (m : (p : X) → G p →ₗ[ℂ] V p) :
    ∀ᶠ p in l, m p (σ p) = ∑ j, u j p • m p (v j p) := by
  filter_upwards [he] with p hp
  rw [hp, map_sum]
  simp only [map_smul]

/-- The reverse growth implication requires neither duals nor removal. -/
theorem slow_of_holOs_expansion {Y : Type*} [TopologicalSpace Y] [Plots Y] {y : Y}
    {π : X → Y} {r : X → ℝ} {a : ι → HolOs y}
    (hπ : Tendsto π l (𝓝 y)) (hr : ∀ᶠ p in l, 0 < r p)
    (hv : ∀ i, Slow l r (fun p ↦ ‖m p (v i p)‖))
    (he : ∀ᶠ p in l, σ p = ∑ i, (a i).rep (π p) • v i p) :
    Slow l r (fun p ↦ ‖m p (σ p)‖) := by
  have hs := Slow.combination (v := fun i p ↦ m p (v i p)) (u := fun i p ↦ (a i).rep (π p))
    (t := fun i ↦ (a i).rep y) hr hv (fun i ↦ (a i).holAt_rep.continuousAt.tendsto.comp hπ)
  exact hs.mono ((measure_expansion (u := fun i p ↦ (a i).rep (π p)) he m).mono
    fun _ hp ↦ le_of_eq (congrArg norm hp))

variable [DecidableEq ι]

/-- Recover the coefficients of any expansion in the original fibre by evaluating
in the measured fibre. Injectivity of `m p` outside the frame span is irrelevant. -/
theorem dualFrame_read_coefficients {u : ι → X → ℂ}
    (he : ∀ᶠ p in l, σ p = ∑ j, u j p • v j p)
    (hd : ∀ᶠ p in l, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0) :
    ∀ᶠ p in l, ∀ i, dual i p (m p (σ p)) = u i p := by
  filter_upwards [measure_expansion he m, hd] with p hp hdp i
  rw [hp]
  exact dualFrame_eval (v := fun j ↦ m p (v j p)) (d := fun j ↦ dual j p) hdp (fun j ↦ u j p) i

/-- Reconstruction is equivalent to agreement with the original coordinates on the
full image filter. This works for arbitrary coefficient representatives. -/
theorem dualFrame_expansion_iff_coefficients {Y : Type*} {π : X → Y} {L : Filter Y}
    {c : ι → Y → ℂ} (hπ : map π l = L)
    (he : ∀ᶠ p in l, σ p = ∑ j, c j (π p) • v j p)
    (hd : ∀ᶠ p in l, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
    (b : ι → Y → ℂ) :
    (∀ᶠ p in l, σ p = ∑ j, b j (π p) • v j p) ↔ ∀ᶠ y in L, ∀ i, b i y = c i y := by
  rw [← hπ, eventually_map]
  constructor
  · intro hb
    filter_upwards [dualFrame_read_coefficients (u := fun i p ↦ b i (π p)) hb hd,
      dualFrame_read_coefficients (u := fun i p ↦ c i (π p)) he hd] with p hbp hcp i
    exact (hbp i).symm.trans (hcp i)
  · intro h
    filter_upwards [he, h] with p hp hcp
    rw [hp]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcp j]

end Frame

variable {δ : Type*} [Fintype δ] {s : Finset δ} {x : δ → ℂ}
  {π : X → δ → ℂ} {c : ι → (δ → ℂ) → ℂ}
local instance : Plots (δ → ℂ) := Plots.ofComplex _
local instance : IsHolModel (δ → ℂ) := isHolModel_ofComplex _

/-- Componentwise sub-polar bounds give a unique simultaneous tuple of analytic
coefficients, even when the product equation has zero derivative at the centre. -/
theorem existsUnique_snc_germs_of_rpow
    (hc : ∀ i, ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, AnalyticAt ℂ (c i) y)
    (hb : ∀ i, ∃ ε C : ℝ, ε < 1 ∧
      ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, ‖c i y‖ ≤ C * ‖∏ k ∈ s, y k‖ ^ (-ε)) :
    ∃! a : ι → HolOs x, ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, ∀ i, (a i).rep y = c i y := by
  have he (i : ι) : ∃ a : HolOs x, a.rep =ᶠ[𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x] c i := by
    obtain ⟨ε, C, hε, hi⟩ := hb i
    obtain ⟨g, hg, he⟩ := removable_snc_of_rpow (hc i) hε hi
    exact ⟨holGerm x g, ((rep_holGerm (holAt_of_analyticAt hg)).filter_mono
      nhdsWithin_le_nhds).trans he⟩
  choose a ha using he
  refine ⟨a, eventually_all.mpr ha, ?_⟩
  intro b hb'
  obtain ⟨hp, hn⟩ := regular_product (s := s) (q := fun i (y : δ → ℂ) ↦ y i)
    (fun i _ ↦ regular_coordinate x i)
  funext i
  have hi : (b i).rep =ᶠ[𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x] c i := eventually_all.mp hb' i
  exact HolOs.ext_rep (analytic_eq_of_off hp hn (holAt_iff.mp (b i).holAt_rep)
    (holAt_iff.mp (a i).holAt_rep) (hi.trans (ha i).symm))

omit [Fintype δ] in
private theorem snc_radius_pos
    (hπ : map π l = 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x) : ∀ᶠ p in l, 0 < ‖∏ k ∈ s, π p k‖ := by
  have hn : ∀ᶠ y in map π l, (∏ k ∈ s, y k) ≠ 0 := hπ.symm ▸ self_mem_nhdsWithin
  exact (eventually_map.mp hn).mono fun _ hy ↦ norm_pos_iff.mpr hy

variable [DecidableEq ι]

section Coefficients
variable {τ : (p : X) → V p} {frame : ι → (p : X) → V p}
  (hτ : Slow l (fun p ↦ ‖∏ k ∈ s, π p k‖) (fun p ↦ ‖τ p‖))
  (hπ : map π l = 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x)
  (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * ‖∏ k ∈ s, π p k‖ ^ (-α))
  (hframe : ∀ᶠ p in l, τ p = ∑ j, c j (π p) • frame j p)
  (hdual : ∀ᶠ p in l, ∀ i j, dual i p (frame j p) = if i = j then 1 else 0)
  (hc : ∀ i, ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, AnalyticAt ℂ (c i) y)
include hτ hπ hb hframe hdual hc

/-- The metric estimate lives upstairs; `hπ` transfers it to the whole SNC complement. -/
theorem Slow.existsUnique_dualFrame_germs_snc :
    ∃! a : ι → HolOs x, ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, ∀ i, (a i).rep y = c i y := by
  apply existsUnique_snc_germs_of_rpow hc
  intro i
  obtain ⟨ε, C, hε, -, hi⟩ := hτ.dualFrame_coefficients_rpow
    (u := fun j p ↦ c j (π p)) (snc_radius_pos hπ) hb hframe hdual i
  refine ⟨ε, C, hε, ?_⟩
  rw [← hπ, eventually_map]
  exact hi

/-- All coefficients extend together as one analytic vector on the chart. -/
theorem Slow.dualFrame_coefficients_extend_snc :
    ∃ g : (δ → ℂ) → ι → ℂ, AnalyticAt ℂ g x ∧ g =ᶠ[𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x] (fun y i ↦ c i y) := by
  obtain ⟨a, ha, -⟩ := hτ.existsUnique_dualFrame_germs_snc hπ hb hframe hdual hc
  exact ⟨fun y i ↦ (a i).rep y, AnalyticAt.pi (fun i ↦ holAt_iff.mp (a i).holAt_rep),
    ha.mono fun _ hy ↦ funext hy⟩

end Coefficients

section Reconstruction
variable (hπ : map π l = 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x)
  (hb : ∀ i, ∃ α B : ℝ, α < 1 ∧ 0 < B ∧ ∀ᶠ p in l, ‖dual i p‖ ≤ B * ‖∏ k ∈ s, π p k‖ ^ (-α))
  (hframe : ∀ᶠ p in l, σ p = ∑ j, c j (π p) • v j p)
  (hdual : ∀ᶠ p in l, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0)
  (hc : ∀ i, ∀ᶠ y in 𝓝[{y : δ → ℂ | (∏ k ∈ s, y k) ≠ 0}] x, AnalyticAt ℂ (c i) y)
include hπ hb hframe hdual hc

/-- Unique reconstruction in the original fibres, not just after measuring. -/
theorem Slow.existsUnique_dualFrame_expansion_snc
    (hσ : Slow l (fun p ↦ ‖∏ k ∈ s, π p k‖) (fun p ↦ ‖m p (σ p)‖)) :
    ∃! a : ι → HolOs x, ∀ᶠ p in l, σ p = ∑ j, (a j).rep (π p) • v j p := by
  have hm := measure_expansion (u := fun i p ↦ c i (π p)) hframe m
  refine (existsUnique_congr fun a : ι → HolOs x ↦
    dualFrame_expansion_iff_coefficients hπ hframe hdual (fun i ↦ (a i).rep)).mpr ?_
  exact Slow.existsUnique_dualFrame_germs_snc (τ := fun p ↦ m p (σ p))
    (frame := fun i p ↦ m p (v i p)) hσ hπ hb hm hdual hc

/-- With zero-weight frame vectors the converse holds as well. The sub-polar
bound on the dual is used only in the forward direction. -/
theorem slow_iff_existsUnique_dualFrame_expansion_snc
    (hv : ∀ i, Slow l (fun p ↦ ‖∏ k ∈ s, π p k‖) (fun p ↦ ‖m p (v i p)‖)) :
    Slow l (fun p ↦ ‖∏ k ∈ s, π p k‖) (fun p ↦ ‖m p (σ p)‖) ↔
      ∃! a : ι → HolOs x, ∀ᶠ p in l, σ p = ∑ j, (a j).rep (π p) • v j p := by
  refine ⟨Slow.existsUnique_dualFrame_expansion_snc hπ hb hframe hdual hc, ?_⟩
  rintro ⟨a, ha, -⟩
  have ht : Tendsto π l (𝓝 x) := hπ.le.trans nhdsWithin_le_nhds
  exact slow_of_holOs_expansion (a := a) ht (snc_radius_pos hπ) hv ha

end Reconstruction

#print axioms dualFrame_expansion_iff_coefficients
#print axioms Slow.dualFrame_coefficients_extend_snc
#print axioms Slow.existsUnique_dualFrame_germs_snc
#print axioms Slow.existsUnique_dualFrame_expansion_snc
#print axioms slow_iff_existsUnique_dualFrame_expansion_snc
end Positive.Active.Deng
end
