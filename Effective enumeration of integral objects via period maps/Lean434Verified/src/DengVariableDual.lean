import DengDualFrame
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Constructing the frame expansions used by `DengDualFrame` -/
open Filter Matrix
namespace Positive.Active.Deng

variable {ι : Type*} [Fintype ι]

/-- Membership in the span suffices in the original fibre. The measurement `m`
need not be injective; take `m p = LinearMap.id` for a measured section. -/
theorem dualFrame_expansion_of_mem_span [DecidableEq ι] {X : Type*} {l : Filter X}
    {G V : X → Type*} [∀ p, AddCommMonoid (G p)] [∀ p, Module ℂ (G p)]
    [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
    {m : (p : X) → G p →ₗ[ℂ] V p} {s : (p : X) → G p} {v : ι → (p : X) → G p}
    {dual : ι → (p : X) → V p →L[ℂ] ℂ}
    (hspan : ∀ᶠ p in l, s p ∈ Submodule.span ℂ (Set.range fun i => v i p))
    (hdual : ∀ᶠ p in l, ∀ i j, dual i p (m p (v j p)) = if i = j then 1 else 0) :
    ∀ᶠ p in l, s p = ∑ i, dual i p (m p (s p)) • v i p := by
  filter_upwards [hspan, hdual] with p hp hd
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hp
  rw [← hu, map_sum]
  simp only [map_smul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [dualFrame_eval (v := fun j => m p (v j p)) (d := fun j => dual j p) hd u i]

variable {E : Type*}

/-- Both regularity notions use the same inverse matrix. Cramer's formula
reduces regularity to determinants and division by a nonvanishing scalar. -/
private theorem frame_coefficients_aux [DecidableEq ι] {l : Filter E}
    {s : E → ι → ℂ} {v : ι → E → ι → ℂ}
    (P : (E → ℂ) → E → Prop)
    (det : ∀ {A : E → Matrix ι ι ℂ} {p}, (∀ i j, P (fun z => A z i j) p) →
      P (fun z => (A z).det) p)
    (invMul : ∀ {f g : E → ℂ} {p}, P f p → f p ≠ 0 → P g p → P (fun z => (f z)⁻¹ * g z) p)
    (hspan : ∀ᶠ p in l, Submodule.span ℂ (Set.range fun i => v i p) = ⊤)
    (hv : ∀ j k, ∀ᶠ p in l, P (fun z => v j z k) p)
    (hs : ∀ k, ∀ᶠ p in l, P (fun z => s z k) p) :
    ∃ c : ι → E → ℂ, (∀ᶠ p in l, s p = ∑ i, c i p • v i p) ∧
      ∀ i, ∀ᶠ p in l, P (c i) p := by
  let A (p : E) : Matrix ι ι ℂ := Matrix.of fun i j => v j p i
  have mul (p : E) (u : ι → ℂ) : A p *ᵥ u = ∑ i, u i • v i p := by
    rw [← Matrix.vecMul_transpose, Matrix.vecMul_eq_sum]; rfl
  have hd : ∀ᶠ p in l, IsUnit (A p).det := by
    filter_upwards [hspan] with p hp
    apply (A p).isUnit_iff_isUnit_det.mp
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro w
    simp_rw [mul]
    exact (Submodule.top_le_span_range_iff_forall_exists_fun ℂ).mp hp.ge w
  refine ⟨fun i p => ((A p)⁻¹ *ᵥ s p) i, ?_, ?_⟩
  · filter_upwards [hd] with p hp
    rw [← mul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hp, Matrix.one_mulVec]
  · intro i
    filter_upwards [hd, eventually_all.mpr hs,
      eventually_all.mpr (fun j => eventually_all.mpr (hv j))] with p hp hsp hvp
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply]
    refine invMul (det (A := A) (fun j k => hvp k j)) hp.ne_zero ?_
    apply det (A := fun z => (A z).updateCol i (s z))
    intro j k
    by_cases h : k = i
    · simpa [Matrix.updateCol_apply, h] using hsp j
    · simpa [Matrix.updateCol_apply, h, A] using hvp k j

section Analytic
variable [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A square generating frame gives analytic coordinates by Cramer's rule.
Only the entries of the frame and section must be analytic, not the metric. -/
theorem exists_analytic_frame_coefficients_of_span {l : Filter E}
    {s : E → ι → ℂ} {v : ι → E → ι → ℂ}
    (hspan : ∀ᶠ p in l, Submodule.span ℂ (Set.range fun i => v i p) = ⊤)
    (hv : ∀ j k, ∀ᶠ p in l, AnalyticAt ℂ (fun z => v j z k) p)
    (hs : ∀ k, ∀ᶠ p in l, AnalyticAt ℂ (fun z => s z k) p) :
    ∃ c : ι → E → ℂ, (∀ᶠ p in l, s p = ∑ i, c i p • v i p) ∧
      ∀ i, ∀ᶠ p in l, AnalyticAt ℂ (c i) p := by
  classical
  refine frame_coefficients_aux (AnalyticAt ℂ) ?_
    (fun hf hn hg => (hf.inv hn).mul hg) hspan hv hs
  intro A p h
  simp only [Matrix.det_apply']
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h (σ i) i)

end Analytic

open OAI.NumberTheory.Transcendence.Analytic
variable [TopologicalSpace E] [Plots E]

/-- Holomorphic coordinates on a plotted space, without choosing a chart. -/
theorem exists_hol_frame_coefficients_of_span {l : Filter E}
    {s : E → ι → ℂ} {v : ι → E → ι → ℂ}
    (hspan : ∀ᶠ p in l, Submodule.span ℂ (Set.range fun i => v i p) = ⊤)
    (hv : ∀ j k, ∀ᶠ p in l, HolAt (fun z => v j z k) p)
    (hs : ∀ k, ∀ᶠ p in l, HolAt (fun z => s z k) p) :
    ∃ c : ι → E → ℂ, (∀ᶠ p in l, s p = ∑ i, c i p • v i p) ∧
      ∀ i, ∀ᶠ p in l, HolAt (c i) p := by
  classical
  refine frame_coefficients_aux (fun f p => HolAt f p) ?_
    (fun hf hn hg => (hf.inv hn).mul hg) hspan hv hs
  intro A p h
  simp only [Matrix.det_apply']
  apply RegAt.sum
  intro σ _
  exact regAt_const.mul (RegAt.prod fun i _ => h (σ i) i)

#print axioms dualFrame_expansion_of_mem_span
#print axioms exists_analytic_frame_coefficients_of_span
#print axioms exists_hol_frame_coefficients_of_span
end Positive.Active.Deng
