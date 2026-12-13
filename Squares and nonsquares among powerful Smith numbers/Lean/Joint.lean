import JointParams
import JointRate
import JointVdc
import JointFourier
import JointCore

open Filter ComplexConjugate Finset
namespace Smith

theorem joint (D : ℕ) (hD : D = 1 ∨ D = 27) (t : Fin 14 → ℕ)
    (ht : ∀ i, (t i).Prime) (hlt : ∀ i, 5 < t i) (hi : Function.Injective t)
    (v : Fin 14 → ℕ) (hv : ∀ i, v i < 14) :
    Filter.Tendsto (fun k : ℕ => (((Finset.range (10^(10000*k))).filter
      (fun m => ∀ i, S (D * t i ^ 2 * (101^k * m)^2) % 14 = v i)).card : ℝ) /
      ((10:ℝ)^(10000*k))) Filter.atTop (nhds ((1:ℝ)/14^14)) := by
  apply joint_of_vanish D hD t ht hlt hi v hv
  intro a ha
  have hs (m k : ℕ) : (101^k * m)^2 = J.A k * m^2 := by
    rw [mul_pow, J.A, Nat.mul_comm 2 k, pow_mul]
  simp_rw [hs]
  refine vdc (fun k m => J.phase (fun i => D * t i ^ 2) a (J.A k * m^2))
    J.N J.R ?_ J.growN J.vanR (J.decay D hD t ht hlt hi a ha)
  intro k m
  simp [J.phase, ZMod.stdAddChar_apply]
end Smith


#print axioms Smith.joint
