import PadicAutomorphism
import Mathlib

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.Local
namespace Q478.External
noncomputable section
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false
variable {p : Nat.Primes} {ι : Type}

theorem positive_projective_normalize [Fintype ι] (x : ι → Qpbar p) (hx : x ≠ 0) :
    ∃ i : ι, x i ≠ 0 ∧ (∀ j, ‖x j‖ ≤ ‖x i‖) ∧
      ∃ y : ι → integers (Qpbar p), y i = 1 ∧ ∀ j, (y j : Qpbar p) = x j / x i := by
  classical
  have h : ∃ j, x j ≠ 0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨k, hk⟩ := h
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖x j‖)
    ⟨k, Finset.mem_univ _⟩
  have hp : 0 < ‖x i‖ := lt_of_lt_of_le (norm_pos_iff.mpr hk) (hi k (Finset.mem_univ _))
  have hn := norm_pos_iff.mp hp
  have hy (j : ι) : x j / x i ∈ integers (Qpbar p) := by
    apply mem_integers.mpr
    rw [norm_div]
    exact (div_le_one hp).mpr (hi j (Finset.mem_univ _))
  refine ⟨i, hn, fun j => hi j (Finset.mem_univ _), fun j => ⟨_, hy j⟩, ?_, fun _ => rfl⟩
  exact Subtype.ext (div_self hn)

theorem positive_projective_fixed (x : ι → Qpbar p) (i : ι) (hi : x i ≠ 0)
    (y : ι → integers (Qpbar p)) (hy : ∀ j, (y j : Qpbar p) = x j / x i)
    (σ : GQp p) (hσ : ∀ j, σ (x j) * x i = x j * σ (x i)) :
    ∀ j, inertiaMap σ (y j) = y j := by
  intro j
  apply Subtype.ext
  change σ (y j : Qpbar p) = (y j : Qpbar p)
  rw [hy, map_div₀]
  exact (div_eq_div_iff ((map_ne_zero σ).mpr hi) hi).mpr (hσ j)

theorem positive_projective_fixed_scalar (x : ι → Qpbar p) (i : ι) (hi : x i ≠ 0)
    (y : ι → integers (Qpbar p)) (hy : ∀ j, (y j : Qpbar p) = x j / x i)
    (σ : GQp p) (hσ : ∃ c : Qpbar p, ∀ j, σ (x j) = c * x j) :
    ∀ j, inertiaMap σ (y j) = y j := by
  obtain ⟨c, hc⟩ := hσ
  apply positive_projective_fixed x i hi y hy σ
  intro j
  rw [hc, hc]
  ring

#print axioms positive_projective_normalize
#print axioms positive_projective_fixed_scalar
end
end Q478.External
