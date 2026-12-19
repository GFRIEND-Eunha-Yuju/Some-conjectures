import Mathlib

namespace Bridge434.Jac

variable {K σ : Type*} [Field K] {n : ℕ}

theorem frame_projection_bijective (D : Matrix σ (Fin n) K) (b : Fin n → σ)
    (hb : (D.submatrix b id).det ≠ 0) :
    Function.Bijective (fun w : Fin n → K => fun j => D.mulVec w (b j)) := by
  have hu := (Matrix.isUnit_iff_isUnit_det (D.submatrix b id)).mpr (isUnit_iff_ne_zero.mpr hb)
  change Function.Bijective (D.submatrix b id).mulVec
  exact ⟨Matrix.mulVec_injective_iff_isUnit.mpr hu, Matrix.mulVec_surjective_iff_isUnit.mpr hu⟩

/-- Independent tangent vectors admit a coordinate projection giving an
isomorphism on the tangent parameters. -/
theorem exists_frame_projection [Finite σ] (D : Matrix σ (Fin n) K)
    (h : Function.Injective D.mulVec) :
    ∃ b : Fin n → σ, (D.submatrix b id).det ≠ 0 ∧
      Function.Bijective (fun w : Fin n → K => fun j => D.mulVec w (b j)) := by
  classical
  letI := Fintype.ofFinite σ
  have hrow : LinearIndependent K D.transpose.row := Matrix.mulVec_injective_iff.mp h
  have hr : D.rank = n := by
    rw [← Matrix.rank_transpose, hrow.rank_matrix, Fintype.card_fin]
  obtain ⟨κ, f, hf, hs, hind⟩ := exists_linearIndependent' K D.row
  letI : Fintype κ := Fintype.ofInjective f hf
  rw [D.rank_eq_finrank_span_row, ← hs, finrank_span_eq_card hind] at hr
  let e : Fin n ↪ κ := (Fin.castLEEmb hr.ge).trans (Fintype.equivFin κ).symm.toEmbedding
  have hi : LinearIndependent K (D.submatrix (f ∘ e) id).row := hind.comp e e.injective
  have hd : (D.submatrix (f ∘ e) id).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hi)).ne_zero
  exact ⟨f ∘ e, hd, frame_projection_bijective D _ hd⟩

end Bridge434.Jac
