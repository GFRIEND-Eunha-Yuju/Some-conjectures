
import Mathlib

namespace Smith.J

set_option maxHeartbeats 700000 in
theorem growth_arith {A N J K h b V Q : ℕ} (ha : 0 < A) (hn : 0 < N) (hj : 0 < J)
    (hk : 0 < K) (hh : 0 < h) (hb : 0 < b) (hv : 0 < V) (hq : 0 < Q)
    (hs : 100*h < K) (hj₁ : J ≤ A) (hj₂ : A < J*10)
    (hvq : V*Q = N*J*K) (hsmall : (2*A*b*K*h + 4)*K ≤ Q)
    (hcop : Q.Coprime A) :
    2*A*h*N < V*Q ∧
    (∀ m < N, ((2*A*h * (m/Q) * Q / V + 2*A*b*K*h + 4:ℕ):ℝ) / Q ≤ 100*h/(K:ℝ)) ∧
    (2*(V:ℝ)*Q/((↑(2*A*h:ℕ):ℝ)*N)*(Nat.gcd (2*A*b*K) Q)) ≤ 100*(K:ℝ)^2*b := by
  have hpn : 2*A*h*N*K ≤ 20*h*(V*Q) := by
    rw [hvq]
    calc
      _ ≤ 2*(J*10)*h*N*K := by gcongr
      _ = _ := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hvq]
    calc
      _ ≤ 2*(J*10)*h*N := by gcongr
      _ = N*J*(20*h) := by ring
      _ < _ := by gcongr; omega
  · intro m hm
    have h1 : 2*A*h*(m/Q)*Q/V*K ≤ 20*h*Q := by
      apply le_of_mul_le_mul_left _ hv
      calc
        _ = ((2*A*h*(m/Q)*Q/V)*V)*K := by ring
        _ ≤ 2*A*h*(m/Q)*Q*K := Nat.mul_le_mul_right K (Nat.div_mul_le_self _ _)
        _ ≤ 2*A*h*N*K := by
          rw [mul_assoc (2*A*h)]
          exact Nat.mul_le_mul_right K (Nat.mul_le_mul_left _ ((Nat.div_mul_le_self m Q).trans hm.le))
        _ ≤ _ := by convert hpn using 1; ring
    have h2 : (2*A*h*(m/Q)*Q/V + 2*A*b*K*h + 4)*K ≤ 100*h*Q := by
      rw [add_assoc, add_mul]
      have := Nat.mul_le_mul_right Q (show 20*h + 1 ≤ 100*h by omega)
      rw [add_mul, one_mul] at this
      exact (add_le_add h1 hsmall).trans this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast h2
  · have hg : Nat.gcd (2*A*b*K) Q ≤ 2*b*K := by
      apply Nat.le_of_dvd (by positivity)
      have hc := Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_right (2*A*b*K) Q) hcop
      apply hc.dvd_of_dvd_mul_left
      rw [show A*(2*b*K) = 2*A*b*K by ring]
      exact Nat.gcd_dvd_left _ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hh1 : 1 ≤ h := hh
    push_cast
    norm_cast
    calc
      _ ≤ 2*V*Q*(2*b*K) := Nat.mul_le_mul_left _ hg
      _ = 4*b*K*(V*Q) := by ring
      _ = 4*b*K*(N*J*K) := by rw [hvq]
      _ ≤ 4*b*K*(N*(A*h)*K) := by
        have hja : J ≤ A*h := hj₁.trans (Nat.le_mul_of_pos_right _ hh)
        gcongr
      _ ≤ _ := by nlinarith [show 0 ≤ K^2*b*A*h*N from Nat.zero_le _]

end Smith.J


