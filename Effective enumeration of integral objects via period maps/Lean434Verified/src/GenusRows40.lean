import DengRankClumping

/-! # Uniform readout by single-character rows -/
noncomputable section
open Filter Module
set_option autoImplicit false

namespace Positive.Active.Higgs.Plucker.RankClumping
open GeneralSNC Transverse
attribute [local instance] charsFintype

variable {n : ℕ} {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
  [FiniteDimensional ℂ B] {T : Fin n → Module.End ℂ B}

/-- A rank bound on the limiting span gives a fixed, uniformly bounded
inverse estimate with each row supported on one joint primary block. -/
theorem block_rows (hc : ∀ j l, Commute (T j) (T l)) {d : ℕ} (hd : 0 < d)
    (hf : d < finrank ℂ B) {ι : Type} {l : Filter ι} {U : ι → Submodule ℂ B}
    (hr : finrank ℂ (limitSpan l U) ≤ d) :
    ∃ (ψ : Fin d → Character T) (ℓ : ∀ j, block T (ψ j) →ₗ[ℂ] ℂ) (C : ℝ),
      0 < C ∧ ∀ᶠ y in l, ∀ v ∈ U y, ‖v‖ ≤ C * ‖blockReadout hc ψ ℓ v‖ := by
  classical
  have detects (x : B) (hx : x ≠ 0) : ∃ χ, component hc χ x ≠ 0 := by
    by_contra! hall
    exact hx (by simpa [hall] using (sum_components hc x).symm)
  let P (L : B →ₗ[ℂ] ℂ) (_ : ℕ) := ∃ (χ : Character T) (f : block T χ →ₗ[ℂ] ℂ),
    L = f.comp (component hc χ).toLinearMap
  have h0 : P 0 0 := by
    let : Nontrivial B := Module.finrank_pos_iff.mp (hd.trans hf)
    obtain ⟨x,hx⟩ := exists_ne (0 : B)
    obtain ⟨χ,_⟩ := detects x hx
    exact ⟨χ,0,LinearMap.ext fun _ ↦ rfl⟩
  have hs (x : B) (hx : x ≠ 0) : ∃ L i, P L i ∧ L x ≠ 0 := by
    obtain ⟨χ,hχ⟩ := detects x hx
    obtain ⟨f,_,hf'⟩ := exists_dual_vector ℂ _ (norm_ne_zero_iff.mpr hχ)
    refine ⟨f.toLinearMap.comp (component hc χ).toLinearMap,0,⟨χ,f.toLinearMap,rfl⟩,?_⟩
    change f (component hc χ x) ≠ 0
    rw [hf']
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hχ)
  obtain ⟨a,_,ha,hi⟩ := exists_separating_rows P h0 hs _ hr
  choose ψ ℓ he using fun j : Fin d ↦ ha j.val
  refine ⟨ψ,ℓ,?_⟩
  apply uniform_inverse
  intro v hv h
  apply hi v hv
  funext j
  change a j.val v = 0
  rw [he j]
  exact congrFun h j

end Positive.Active.Higgs.Plucker.RankClumping
