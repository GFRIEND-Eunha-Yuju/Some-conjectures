import Q472.Univariate.Residual

/-!
On a rational polynomial curve, any matrix iterate has coordinate
polynomials bounded in degree by a maximal coordinate of the original
curve. This supplies the polynomial data of Curve.RayData.Valid.hpoly.
-/

namespace Q472.Univariate.Coordinates

open Q472.Univariate.Residual

variable {r : ℕ}

theorem iterate_mulVec (A : Matrix (Fin r) (Fin r) ℚ) (d : ℕ) (v : Fin r → ℚ) :
    (A.mulVec)^[d] v = (A ^ d).mulVec v := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, Matrix.mulVec_mulVec, pow_succ']

/-- Apply a rational row to the vector of coordinate polynomials. -/
noncomputable def row (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ) : Polynomial ℚ :=
  ∑ j, Polynomial.C (w j) * P j

theorem eval_row (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ) (t : ℚ) :
    (row w P).eval t = read w (eval P t) := by
  unfold Q472.Univariate.Residual.read Q472.Univariate.Residual.eval
  simp only [row, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]

theorem degree_row (w : Fin r → ℚ) (P : Fin r → Polynomial ℚ) (D : ℕ)
    (hP : ∀ j, (P j).natDegree ≤ D) : (row w P).natDegree ≤ D := by
  suffices ∀ s : Finset (Fin r), (∑ j ∈ s, Polynomial.C (w j) * P j).natDegree ≤ D from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hm : (Polynomial.C (w i) * P i).natDegree ≤ D := by
      calc
        _ ≤ (Polynomial.C (w i)).natDegree + (P i).natDegree := by
          apply Polynomial.natDegree_mul_le
        _ ≤ D := by simpa only [Polynomial.natDegree_C, zero_add] using hP i
    exact le_trans (by apply Polynomial.natDegree_add_le) (max_le hm ih)

theorem eval_rows (A : Matrix (Fin r) (Fin r) ℚ) (P : Fin r → Polynomial ℚ) (t : ℚ) :
    eval (fun i => row (A i) P) t = A.mulVec (eval P t) := by
  funext i
  exact eval_row (A i) P t

theorem hpoly (A : Matrix (Fin r) (Fin r) ℚ) (P : Fin r → Polynomial ℚ)
    (w : Fin r → ℚ) (d : ℕ) (hP : ∃ i, 0 < (P i).natDegree) :
    ∃ (coord : (Fin r → ℚ) → ℚ) (p R q : Polynomial ℚ),
      0 < p.natDegree ∧ q.natDegree ≤ p.natDegree ∧
      (∀ t, p.eval t = coord (eval P t)) ∧
      (∀ t, R.eval t = read w ((A.mulVec)^[d] (eval P t))) ∧
      (∀ t, q.eval t = coord ((A.mulVec)^[d] (eval P t))) := by
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun k => (P k).natDegree) ⟨i, Finset.mem_univ _⟩
  refine ⟨fun v => v j, P j, row w (fun k => row ((A ^ d) k) P),
    row ((A ^ d) j) P, hi.trans_le (hj i (Finset.mem_univ _)),
    degree_row _ _ _ (fun k => hj k (Finset.mem_univ _)), fun _ => rfl, ?_, ?_⟩
  · intro t
    rw [eval_row, eval_rows, iterate_mulVec]
  · intro t
    rw [iterate_mulVec]
    exact eval_row ((A ^ d) j) P t

end Q472.Univariate.Coordinates
