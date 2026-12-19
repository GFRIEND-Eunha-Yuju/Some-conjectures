import JacChart
import JacRank

namespace Bridge434.Jac

open MvPolynomial

variable {K L r : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype r] [DecidableEq r] {d : ℕ}

/-- A full-rank tangent frame has a nonzero maximal coordinate minor. -/
theorem tangent_minor (C : Matrix (r ⊕ Fin d) (r ⊕ Fin d) L) (hc : C.det ≠ 0) :
    ∃ b : Fin d → r ⊕ Fin d, (C.submatrix b Sum.inr).det ≠ 0 := by
  classical
  let T : Matrix (r ⊕ Fin d) (Fin d) L := C.submatrix id Sum.inr
  have hi : LinearIndependent L T.col :=
    (Matrix.linearIndependent_cols_of_det_ne_zero hc).comp Sum.inr Sum.inr_injective
  have hrow : LinearIndependent L T.transpose.row := hi
  have hr : T.rank = d := by
    rw [← Matrix.rank_transpose, hrow.rank_matrix, Fintype.card_fin]
  obtain ⟨κ, f, hf, hs, hind⟩ := exists_linearIndependent' L T.row
  letI : Fintype κ := Fintype.ofInjective f hf
  rw [T.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hind] at hr
  let e : Fin d ↪ κ := (Fin.castLEEmb hr.ge).trans (Fintype.equivFin κ).symm.toEmbedding
  have hb : LinearIndependent L (C.submatrix (f ∘ e) Sum.inr).row := hind.comp e e.injective
  exact ⟨f ∘ e, ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hb)).ne_zero⟩

/-- The gradient rows are independent in the chosen normal coordinates.
The standard-chart outputs then have no common zero at this point. -/
theorem output_nonzero (g : r → MvPolynomial (r ⊕ Fin d) K) (x : r ⊕ Fin d → L)
    (a : r ⊕ Fin d) (C : Matrix (r ⊕ Fin d) (r ⊕ Fin d) L)
    (hc : C.det ≠ 0) (h : ∀ i j, (chartGrad g x * C) i (.inr j) = 0)
    (hx : x a = 1) (ha : ∀ j, C a (.inr j) = 0)
    (hn : ((chartGrad g x * C).submatrix id Sum.inl).det ≠ 0) :
    ∃ b : Fin d → r ⊕ Fin d, aeval x (outputPoly (Equiv.refl _) g a b) ≠ 0 := by
  obtain ⟨b, hb⟩ := tangent_minor C hc
  refine ⟨b, ?_⟩
  rw [eval_stack]
  intro hz
  have hdet := Matrix.det_mul (stack (chartGrad g x) (twistMatrix x a b)) C
  rw [stack_mul, det_stack_zero _ _ h, hz, zero_mul] at hdet
  have hz' : (C.submatrix id Sum.inr) a = 0 := funext ha
  have ht : ((twistMatrix x a b * C).submatrix id Sum.inr).det =
      (C.submatrix b Sum.inr).det := det_twistMatrix_mul x a b (C.submatrix id Sum.inr) hx hz'
  rw [ht] at hdet
  exact mul_ne_zero hn hb hdet

end Bridge434.Jac
