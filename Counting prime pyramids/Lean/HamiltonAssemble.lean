import HamiltonDelete
import HamiltonCount
import HamiltonFactor
import HamiltonTransport

namespace Q404
open scoped Classical

def LongFactorStatement : Prop :=
  ∀ {α : Type} [Fintype α] (E : α → α → Prop) (ν τ γ ξ : ℝ),
  32 < Fintype.card α * ν ^ 3 → 0 < ν → ν ≤ τ → 2 * τ + ξ < γ →
  γ < 1 → 0 < ξ → ξ < ν^2/4 → Robust E ν τ → MinDegree E γ → MinDegree (flip E) γ →
  ∃ σ : Equiv.Perm α, (∀ i, E i (σ i)) ∧
    ∀ i, ξ * Fintype.card α / 2 ≤ ((Finset.univ.filter fun j => σ.SameCycle i j).card : ℝ)

def AbsStatement : Prop :=
  ∀ {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop) (ν τ γ : ℝ) (d : ℕ),
  0 < ν → ν ≤ τ → τ ≤ γ / 16 → γ < 1 → 8 ≤ d →
  10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log (Fintype.card α)^2 ≤ Fintype.card α →
  3 ≤ Fintype.card α → Robust E ν τ → Robust (flip E) ν τ →
  MinDegree E γ → MinDegree (flip E) γ →
  ∃ S : Finset α, (S.card:ℝ) ≤ ν * Fintype.card α / 2 ∧
    ∀ σ : Equiv.Perm {i // i ∉ S}, (∀ i : {j // j ∉ S}, E i (σ i)) →
    (∀ T : Finset {i // i ∉ S}, (∀ i ∈ T, ∀ j ∈ T, σ.SameCycle i j → i=j) → T.card ≤ d) →
    ∃ ρ : Equiv.Perm α, (∀ i, E i (ρ i)) ∧ ∀ i j, ρ.SameCycle i j

theorem hamilton_of_factor_abs (hf : LongFactorStatement) (ha : AbsStatement)
    {α : Type} [Fintype α] [DecidableEq α] (E : α → α → Prop)
    (ν τ γ : ℝ) (d : ℕ) (hν : 0 < ν) (hτ : ν ≤ τ)
    (hγ : τ ≤ γ/16) (hg : γ < 1) (hd : 8 ≤ d)
    (hd' : 64 ≤ d * ν^2)
    (hn : 10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log (Fintype.card α)^2 ≤ Fintype.card α)
    (hn' : 3 ≤ Fintype.card α) (hnv : 1024 < Fintype.card α * ν ^ 3)
    (ho : Robust E ν τ) (hi : Robust (flip E) ν τ)
    (hdo : MinDegree E γ) (hdi : MinDegree (flip E) γ) :
    ∃ σ : Equiv.Perm α, (∀ i, E i (σ i)) ∧ ∀ i j, σ.SameCycle i j := by
  unfold AbsStatement at ha
  unfold LongFactorStatement at hf
  obtain ⟨S,hs,absorb⟩ := ha E ν τ γ d hν hτ hγ hg hd hn hn' ho hi hdo hdi
  have hs' := (survivors_bound S hs hτ hγ hg).1
  let β := {x // x ∉ S}
  have hp : 0 < Fintype.card β := by
    have h : 0 < (Fintype.card α : ℝ) := by exact_mod_cast (show 0 < Fintype.card α by omega)
    have : 0 < (Fintype.card β : ℝ) := by linarith
    exact_mod_cast this
  have hm : 32 < Fintype.card β * (ν/2)^3 := by
    linarith only [hnv, mul_le_mul_of_nonneg_right hs' (show 0 ≤ ν^3 by positivity)]
  obtain ⟨σ,he,hl⟩ := hf (fun i j : β => E i j) (ν/2) (2*τ) (γ/2) (ν^2/32)
    hm (by positivity) (by linarith)
    (by nlinarith [mul_nonneg hν.le (show 0 ≤ 1 - ν by linarith)])
    (by linarith) (by positivity) (by nlinarith [sq_pos_of_pos hν])
    (ho.delete S hs hν hτ hγ hg) (hdo.delete S hs hν hτ hγ hg)
    (hdi.delete S hs hν hτ hγ hg)
  apply absorb σ he
  refine fewCycles σ d hp ?_
  intro i
  linarith only [mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg (α := ℝ) (Fintype.card β)),
    mul_le_mul_of_nonneg_left (hl i) (Nat.cast_nonneg (α := ℝ) d)]

theorem hamilton_contract_of (hf : LongFactorStatement) (ha : AbsStatement)
    {n : ℕ} (E : Fin n → Fin n → Prop) (p : Equiv.Perm (Fin n)) (ν τ γ : ℝ) (d : ℕ)
    (hν : 0 < ν) (hτ : ν ≤ τ) (hγ : τ ≤ γ/16) (hg : γ < 1)
    (hd : 8 ≤ d) (hd' : 64 ≤ d * ν^2)
    (hn : 10^8 * (d:ℝ)^2 * ν⁻¹^6 * Real.log n ^ 2 ≤ n)
    (hn' : 3 ≤ n) (hnv : 1024 < n * ν ^ 3) (ho : Robust E ν τ)
    (hi : Robust (flip E) ν τ) (hdo : MinDegree E γ) (hdi : MinDegree (flip E) γ) :
    ∃ σ : Equiv.Perm (Fin n), (∀ i, E i (p (σ i))) ∧ ∀ i j, σ.SameCycle i j := by
  exact hamilton_of_factor_abs hf ha (fun i j => E i (p j)) ν τ γ d hν hτ hγ hg hd hd'
    (by simpa using hn) (by simpa using hn') (by simpa using hnv)
    (ho.rightPerm p) (hi.leftPerm p) (hdo.rightPerm p) (fun i => hdi (p i))
theorem longFactorProof : LongFactorStatement := @long_factor
end Q404

