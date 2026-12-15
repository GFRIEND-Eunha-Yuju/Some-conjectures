import Mathlib

namespace Bridge434.Jac

variable {K ι σ : Type*} [Field K] [Fintype ι] [Fintype σ]

private theorem select_rows (A : Matrix ι σ K) (k : ℕ) (h : k ≤ A.rank) :
    ∃ a : Fin k → ι, LinearIndependent K (A.row ∘ a) := by
  classical
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' K A.row
  letI : Fintype κ := Fintype.ofInjective f hf
  rw [A.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hi] at h
  let e : Fin k ↪ κ := (Fin.castLEEmb h).trans (Fintype.equivFin κ).symm.toEmbedding
  exact ⟨f ∘ e, hi.comp e e.injective⟩

theorem le_rank_iff_exists_minor (A : Matrix ι σ K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ a : Fin k → ι, ∃ b : Fin k → σ, (A.submatrix a b).det ≠ 0 := by
  classical
  constructor
  · intro h
    obtain ⟨a, ha⟩ := select_rows A k h
    have hr : LinearIndependent K (A.submatrix a id).row := ha
    have ht : k ≤ (A.submatrix a id).transpose.rank := by
      rw [Matrix.rank_transpose, hr.rank_matrix, Fintype.card_fin]
    obtain ⟨b, hb⟩ := select_rows (A.submatrix a id).transpose k ht
    have hc : LinearIndependent K (A.submatrix a b).col := hb
    exact ⟨a, b, ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_cols_iff_isUnit.mp hc)).ne_zero⟩
  · rintro ⟨a, b, hd⟩
    have hr := (Matrix.linearIndependent_rows_of_det_ne_zero hd).rank_matrix
    have h := A.rank_submatrix_le a b
    change (A.submatrix a b).rank = Fintype.card (Fin k) at hr
    rwa [hr, Fintype.card_fin] at h

end Bridge434.Jac
