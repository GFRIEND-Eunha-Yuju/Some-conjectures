import Q476.CurveBivariate

/-! A height bound for a rectangular array of monomials and the quotient
of two linear combinations of that array. -/

namespace Q476.CurveBivariateHeight

open Height Q476.CurveBivariate

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {D N : ℕ}

theorem height_coeff {ι : Type*} [Fintype ι] (A : ι → K) :
    logHeight A ≤ ∑ i, logHeight₁ (A i) := by
  classical
  let t := fun i : ι => ![A i, (1 : K)]
  have hn (i : ι) : t i ≠ 0 := by
    intro h
    exact one_ne_zero (congrFun h 1)
  let f : ι → ι → Fin 2 := fun i j => if j = i then 0 else 1
  have eq : (fun I : ι → Fin 2 => ∏ j, t j (I j)) ∘ f = A := by
    funext i
    change (∏ j, t j (f i j)) = A i
    rw [Finset.prod_eq_single i]
    · simp [f, t]
    · intro j _ hj
      simp [f, hj, t]
    · simp
  have h := logHeight_comp_le f (fun I : ι → Fin 2 => ∏ j, t j (I j))
  rw [eq, logHeight_fun_prod_eq (ι := fun _ : ι => Fin 2) hn] at h
  simpa only [t, logHeight₁_eq_logHeight] using h

private theorem powers_ne (n : ℕ) (x : K) :
    (fun i : Fin (n+1) => x ^ i.val) ≠ 0 := by
  intro h
  simpa using congrFun h 0

theorem powers (n : ℕ) (x : K) :
    logHeight (fun i : Fin (n+1) => x ^ i.val) ≤ (n : ℝ) * logHeight₁ x := by
  induction n with
  | zero =>
    have one : (fun i : Fin (0+1) => x ^ i.val) = 1 := by
      funext i
      have hi : i.val = 0 := by omega
      simp [hi]
    rw [one, logHeight_one]
    simp
  | succ n ih =>
    let f : Fin (n+2) → Fin (n+1) × Fin 2 := Fin.cases (0,1) (fun i => (i,0))
    have hn : ![x, (1 : K)] ≠ 0 := fun h => one_ne_zero (congrFun h 1)
    have eq : (fun ij : Fin (n+1) × Fin 2 => x ^ ij.1.val * ![x, (1 : K)] ij.2) ∘ f =
        (fun i : Fin (n+2) => x ^ i.val) := by
      funext i
      cases i using Fin.cases with
      | zero => simp [f]
      | succ i => simp [f, pow_succ]
    have h := logHeight_comp_le f
      (fun ij : Fin (n+1) × Fin 2 => x ^ ij.1.val * ![x, (1 : K)] ij.2)
    rw [eq, logHeight_fun_mul_eq (powers_ne n x) hn, ← logHeight₁_eq_logHeight] at h
    push_cast
    linarith

theorem rectangle (D N : ℕ) (x y : K) :
    logHeight (fun ij : Fin D × Fin (N+1) => x ^ ij.1.val * y ^ ij.2.val) ≤
      (D : ℝ) * logHeight₁ x + (N : ℝ) * logHeight₁ y := by
  let f : Fin D × Fin (N+1) → Fin (D+1) × Fin (N+1) := fun ij => (ij.1.castSucc,ij.2)
  have h := logHeight_comp_le f
    (fun ij : Fin (D+1) × Fin (N+1) => x ^ ij.1.val * y ^ ij.2.val)
  rw [logHeight_fun_mul_eq (powers_ne D x) (powers_ne N y)] at h
  exact h.trans (add_le_add (powers D x) (powers N y))

def coefficients (p q : Table K D N) (j : Fin 2 × (Fin D × Fin (N+1))) : K :=
  if j.1 = 0 then p j.2 else q j.2

theorem comparison (p q : Table K D N) (x y : K) (h : Valid p q x y) :
    ((4*N : ℕ) : ℝ) * logHeight₁ x ≤
      (totalWeight K : ℝ) * Real.log (Nat.card (Fin D × Fin (N+1))) +
      (∑ j, logHeight₁ (coefficients p q j)) +
        ((D : ℝ) * logHeight₁ x + (N : ℝ) * logHeight₁ y) := by
  have linear := logHeight_linearMap_apply_le (coefficients p q)
    (fun ij : Fin D × Fin (N+1) => x ^ ij.1.val * y ^ ij.2.val)
  have eq : (fun j : Fin 2 => ∑ ij, coefficients p q (j,ij) *
      (x ^ ij.1.val * y ^ ij.2.val)) = ![eval p x y, eval q x y] := by
    funext j
    fin_cases j <;> simp [coefficients, eval]
  rw [eq, ← logHeight₁_div_eq_logHeight, ← (eq_div_iff h.1).mpr h.2, logHeight₁_pow] at linear
  exact linear.trans (add_le_add (add_le_add le_rfl (height_coeff _)) (rectangle D N x y))

end Q476.CurveBivariateHeight
