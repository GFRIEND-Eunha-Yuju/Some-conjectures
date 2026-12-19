import JacRight
import JacNonzero

namespace Bridge434.Jac

variable {K r : Type*} [Field K] [Fintype r] [DecidableEq r] {n : ℕ}
    (G : Matrix r (r ⊕ Fin n) K) (D : Matrix (r ⊕ Fin n) (Fin n) K)

theorem tangent_completion_of_minor (hd : Function.Injective D.mulVec)
    (hg : G * D = 0) (hm : ∃ a : r → r ⊕ Fin n, (G.submatrix id a).det ≠ 0) :
    ∃ C : Matrix (r ⊕ Fin n) (r ⊕ Fin n) K, C.det ≠ 0 ∧
      C.submatrix id Sum.inr = D ∧ (G * C).submatrix id Sum.inl = 1 := by
  obtain ⟨R, hr⟩ := exists_right_inverse_of_minor G hm
  let C : Matrix (r ⊕ Fin n) (r ⊕ Fin n) K := Matrix.of fun i => Sum.elim (R i) (D i)
  have expand (v : r ⊕ Fin n → K) :
      C.mulVec v = R.mulVec (v ∘ Sum.inl) + D.mulVec (v ∘ Sum.inr) := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.add_apply] <;> rfl
  have proj (v : r ⊕ Fin n → K) : G.mulVec (C.mulVec v) = v ∘ Sum.inl := by
    rw [expand, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hr, hg, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  have hi : Function.Injective C.mulVec := by
    intro u v he
    have hl : u ∘ Sum.inl = v ∘ Sum.inl := by rw [← proj u, he, proj v]
    rw [expand, expand, hl] at he
    have hr' := hd (add_left_cancel he)
    funext i
    cases i with
    | inl j => exact congrFun hl j
    | inr j => exact congrFun hr' j
  exact ⟨C, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hi)).ne_zero, rfl, hr⟩

theorem accepted_twists (hd : Function.Injective D.mulVec)
    (hg : G * D = 0) (hm : ∃ a : r → r ⊕ Fin n, (G.submatrix id a).det ≠ 0)
    (x : r ⊕ Fin n → K) (a : r ⊕ Fin n) (hx : x a = 1) (ha : D a = 0) :
    ∃ b : Fin n → r ⊕ Fin n, (stack G (twistMatrix x a b)).det ≠ 0 := by
  obtain ⟨C, hc, he, hi⟩ := tangent_completion_of_minor G D hd hg hm
  subst D
  obtain ⟨b, hb⟩ := tangent_minor C hc
  have hz : ∀ i j, (G * C) i (.inr j) = 0 :=
    fun i j => congrArg (fun B : Matrix r (Fin n) K => B i j) hg
  refine ⟨b, fun h => ?_⟩
  have ht := Matrix.det_mul (stack G (twistMatrix x a b)) C
  rw [stack_mul, det_stack_zero _ _ hz, hi, Matrix.det_one, one_mul, h, zero_mul] at ht
  exact hb ((det_twistMatrix_mul x a b (C.submatrix id Sum.inr) hx ha).symm.trans ht)

end Bridge434.Jac
