import Q476.GeometricInterpolation
import Q476.GeomArithmeticBridge
import Q476.AlgoVectorTransfer
import Q476.GeomGraded

/-! Raise every entry of an existing vector to the same positive
power. Its nonzero locus is unchanged. This allows a second finite
family to interpolate all previously excluded pairs. -/

namespace Q476.GeomPowerFamily

open Algo VectorCert GeomGraded

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {n d : ℕ}

theorem degree_power {p : MvPolynomial (Vars n d) K} {m : ℕ} {c : Fin n → ℕ}
    (h : GeomLocal.HasDegrees (D := fun _ => Fin d) p m c) (t : ℕ) :
    GeomLocal.HasDegrees (D := fun _ => Fin d) (p ^ (t+1)) (m*(t+1)) c := by
  induction t with
  | zero => simpa using h
  | succ t ih =>
    have deg : (fun i => m * (t+1) * c i) + (fun i => m * c i) =
        (fun i => m * (t+1+1) * c i) := by
      funext i
      simp only [Pi.add_apply]
      ring
    have hp := (hasDegrees_scaled_iff.mpr ih).mul (hasDegrees_scaled_iff.mpr h)
    rw [deg, ← Nat.mul_succ, ← pow_succ] at hp
    exact hasDegrees_scaled_iff.mp hp

theorem works_power (P : GeomArithmeticBridge.Vector K d n)
    (x : Fin n → Fin d → L) (y : Fin d → L) {m e : ℕ}
    (h : WorksMv (fun j => MvPolynomial.map (algebraMap K L) (P j)) x y m e) (t : ℕ) :
    WorksMv (fun j => MvPolynomial.map (algebraMap K L) (P j ^ (t+1)))
      x y (m*(t+1)) e := by
  obtain ⟨F, hn, he, hc⟩ := h
  refine ⟨fun j => F j ^ (t+1), ?_, ?_, ?_⟩
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp hn
    exact Function.ne_iff.mpr ⟨j, pow_ne_zero _ hj⟩
  · intro j
    simpa only [map_pow] using congrArg (fun a : L => a ^ (t+1)) (he j)
  · intro i j
    rw [show m * (t+1) * (e+1) = m * (e+1) * (t+1) by ring,
      pow_mul (y j) (m*(e+1)) (t+1), pow_mul (y i) (m*(e+1)) (t+1), ← mul_pow, ← mul_pow, hc i j]

theorem complete [Algebra.IsAlgebraic K L] {s m B : ℕ}
    (P : Fin s → GeomArithmeticBridge.Vector K d 1)
    (hm : 0 < m)
    (hd : ∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d) (P i j) m ![B])
    (S : Set (NormalPoint L d × NormalPoint L d))
    (bad : Set (NormalPoint L d × NormalPoint L d)) (finite : bad.Finite)
    (h : ∀ x y, (x,y) ∈ S → (x,y) ∉ bad → ∃ i,
      WorksMv (fun j => MvPolynomial.map (algebraMap K L) (P i j)) ![x.val] y.val m 1) :
    ∃ (l r : ℕ) (Q : Fin r → GeomArithmeticBridge.Vector K d 1),
      0 < l ∧
      (∀ i j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d) (Q i j) l ![B]) ∧
      ∀ x y, (x,y) ∈ S → ∃ i,
        WorksMv (fun j => MvPolynomial.map (algebraMap K L) (Q i j)) ![x.val] y.val l 1 := by
  classical
  obtain ⟨N,hN⟩ := GeometricInterpolation.finite_pairs (K := K) B bad finite
  have large : N ≤ m * (N+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hm)
  obtain ⟨k,R,hR,hr⟩ := hN _ large
  let a := Fintype.equivFin (Fin s ⊕ Fin k)
  let Q : Fin s ⊕ Fin k → GeomArithmeticBridge.Vector K d 1 :=
    Sum.elim (fun i j => P i j ^ (N+1)) R
  refine ⟨m*(N+1), _, fun i => Q (a.symm i), Nat.mul_pos hm (Nat.succ_pos _), ?_, ?_⟩
  · intro i j
    change GeomLocal.HasDegrees (D := fun _ : Fin 1 => Fin d)
      (Q (a.symm i) j) (m*(N+1)) ![B]
    cases a.symm i with
    | inl u => exact degree_power (hd u j) N
    | inr u => exact hR u j
  intro x y hxy
  by_cases he : (x,y) ∈ bad
  · obtain ⟨u,hu⟩ := hr x y he
    refine ⟨a (Sum.inr u), ?_⟩
    simp only [a.symm_apply_apply]
    exact hu
  · obtain ⟨u,hu⟩ := h x y hxy he
    refine ⟨a (Sum.inl u), ?_⟩
    simp only [a.symm_apply_apply]
    exact works_power (P u) ![x.val] y.val hu N

end Q476.GeomPowerFamily
