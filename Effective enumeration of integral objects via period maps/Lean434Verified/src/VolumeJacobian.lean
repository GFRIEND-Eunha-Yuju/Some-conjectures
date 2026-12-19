import VolumeCut
import JacBlocks
import JacProjective
import JacRep

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence Bridge434.Jac
open MvPolynomial

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3600000

variable {k : Type} [Field k] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {β r : Type} [Fintype r] [DecidableEq r] {n m : ℕ}

/-- Stalk relations, coverage by Jacobian minors and polynomial evaluation
are the three obligations on the list of computed determinant blocks. -/
theorem valid_of_jacobian_blocks (h : SmoothN π n) (e : ProjectiveEmbedding π)
    (α : k) (c : Coeff) (eqs : EqProjective)
    (ρ : r ⊕ Fin n ≃ Fin e.n)
    (ord : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (blocks : List β) (q : β → Fin m → Poly)
    (g : β → r → MvPolynomial (r ⊕ Fin n) k)
    (he : ∀ i : Fin e.n, patchIndex c eqs = i.val →
      ∀ {F : Type} [Field F] [Algebra k F] (y : X.pt F),
      π.pt y = Sp.pt (algebraMap k F) → y.support ∈ (e.patch i).U →
      letI := (π.spOs y.support).toAlgebra
      let z := fun j => e.ratio i (ρ j) y.support
      let G := fun l => (Matrix.of fun a j => aeval z (pderiv j (g l a))).map y.evalOs
      (∀ l ∈ blocks, ∀ a, aeval z (g l a) = 0) ∧
      (∃ l ∈ blocks, ∃ a : r → r ⊕ Fin n, ((G l).submatrix id a).det ≠ 0) ∧
      (∀ l ∈ blocks, ∀ j, (q l j).eval (algebraMap k F α) ((e.patch i).coord y) =
        (stack (G l) (pairRows (y.evalOs ∘ z) (ord j))).det)) :
    VolumeInput.Valid (c, eqs, 2*n, (blocks.map q).map List.ofFn) α e := by
  intro i hi
  refine ⟨pullLine e, pullCoords e, m, fun j => rawVolume h (pullCoords e ∘ ρ) (ord j),
    blocks.map q, rfl, pullCoords_generates e, pullCoords_rep e i,
    projective_generates h e ρ ord, ?_⟩
  apply guarded_raw_realizes
  intro F _ _ y hy hu
  obtain ⟨b, hu', ht, hs, hz⟩ := projective_chart h e ρ i hu
  obtain ⟨hg, hm, hv⟩ := he i hi y hy hu
  refine positive_blocks h (e.patch i) α y (pullCoords e) ρ (e.ratio i ∘ ρ)
    (ρ.symm i) b ?_ ?_ ?_ hz ord blocks q g hg hm hv
  · simpa only [Equiv.apply_symm_apply] using hu'
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using ht
  · intro j
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hs (ρ j)

#print axioms valid_of_jacobian_blocks

end Q478.External
