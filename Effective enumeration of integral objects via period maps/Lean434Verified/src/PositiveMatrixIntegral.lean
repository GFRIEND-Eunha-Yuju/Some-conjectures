import PositiveProjectiveNorm

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local

namespace Q478.External
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1800
variable {p : Nat.Primes} {m : ℕ}

theorem positive_matrix_integral (ι : qbar →+* Qpbar p) (L : Fin m → qbar)
    (hL : L ≠ 0) (C : Fin m → Fin m → qbar) (hC : ∀ a b, ‖ι (C a b)‖ ≤ 1)
    (u : qbar) (hu : ∀ a, u * L a = ∑ b, C a b * L b) : ‖ι u‖ ≤ 1 := by
  have hn : (fun a => ι (L a)) ≠ 0 := by
    intro he
    apply hL
    funext a
    apply ι.injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun he a
  obtain ⟨a, ha, _, y, _, hy⟩ := positive_projective_normalize (fun i => ι (L i)) hn
  have he : ι u = ∑ b, ι (C a b) * (y b : Qpbar p) := by
    have h := congrArg ι (hu a)
    simp only [map_sum, map_mul] at h
    calc
      ι u = ι u * ι (L a) / ι (L a) := (mul_div_cancel_right₀ _ ha).symm
      _ = ∑ b, ι (C a b) * (y b : Qpbar p) := by
        rw [h, Finset.sum_div]
        apply Finset.sum_congr rfl
        intro b _
        rw [hy b, mul_div_assoc]
  apply mem_integers.mp
  rw [he]
  exact sum_mem fun b _ => mul_mem (mem_integers.mpr (hC a b)) (y b).property

#print axioms positive_matrix_integral
end Q478.External
