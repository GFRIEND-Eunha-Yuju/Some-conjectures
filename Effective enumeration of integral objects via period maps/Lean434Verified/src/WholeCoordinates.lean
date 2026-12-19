import WholePartrec

/-! # Finite morphisms in the coordinates of `Positive.Whole.Certificate` -/

open AlgebraicGeometry CategoryTheory Limits

namespace Positive.Whole

/-- Over an affine base, a finite morphism admits projective coordinates indexed
by a positive `Fin m`. The extra coordinate defines the standard affine chart,
so neither nonemptiness of the source nor Noetherianity of the base is needed. -/
theorem finite_coordinates {N Z : Scheme.{0}} (p : N ⟶ Z) [IsFinite p] [IsAffine Z] :
    ∃ (m : ℕ) (_ : 0 < m) (c : N ⟶ PSpace (Fin m)), IsClosedImmersion (prod.lift p c) := by
  have : IsAffine N := isAffine_of_isAffineHom p
  obtain ⟨σ, _, g, hg, hclosed⟩ := exists_isClosedImmersion_affineSpace p
  let := Fintype.ofFinite σ
  let i : Fin (Fintype.card σ + 1) := 0
  let e : {j // j ≠ i} ≃ σ := (finSuccAboveEquiv i).symm.trans (Fintype.equivFin σ).symm
  have : IsIso (AffineSpace.reindex e Z) := by
    change IsIso ((AffineSpace.functor.mapIso e.toIso.op).app Z).hom
    infer_instance
  let h := g ≫ AffineSpace.reindex e Z ≫ PSpace.ofAffine Z i
  have hover : h ≫ prod.fst = p := by
    simp only [h, Category.assoc, PSpace.ofAffine_fst, AffineSpace.reindex_over, hg]
  have : IsImmersion h := by unfold h; infer_instance
  -- The immersion is proper since its composite with the separated projection is finite.
  have : IsProper h :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [hover]; infer_instance)
  refine ⟨Fintype.card σ + 1, Nat.succ_pos _, h ≫ prod.snd, ?_⟩
  rw [← hover, ← prod.comp_lift, prod.lift_fst_snd, Category.comp_id]
  exact ⟨⟨h.isEmbedding, h.isClosedMap.isClosed_range⟩⟩

#print axioms finite_coordinates

end Positive.Whole
