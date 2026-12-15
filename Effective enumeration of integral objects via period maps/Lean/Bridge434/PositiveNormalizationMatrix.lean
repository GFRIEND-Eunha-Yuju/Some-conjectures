import PositiveAffineMatrix
import PositiveNormalizationLocus
import PositiveBaseCoords
import PositiveNormalizationPoints
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open scoped TensorProduct
namespace Positive
noncomputable section
set_option maxHeartbeats 4800000
set_option synthInstance.maxSize 3000
set_option backward.isDefEq.respectTransparency false
variable {U : Type} [CommRing U] {k r : ℕ}
  {X T N : Scheme.{0}} [IsAffine T] [IsAffine N]

theorem normalization_matrix (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (π : X ⟶ Sp qbar) [LocallyOfFiniteType π]
    (W : X.Opens) (hw : IsCompact (W : Set X))
    (b : Fin r → X.Raw) (hb : ∀ i, X.RegOn W (b i))
    (j : X ⟶ T) [IsOpenImmersion j] (i₀ : T ⟶ Sp (qbar ⊗[ℤ] U)) [IsFinite i₀]
    (q : T ⟶ N) [IsFinite q] [Etale q]
    (hc : (j ≫ i₀) ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = π)
    (hne : ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W)
    {Z : Scheme.{0}} (p : N ⟶ Z) (ι : Z ⟶ Sp (qbar ⊗[ℤ] U)) [Mono ι]
    (hi : i₀ = q ≫ p ≫ ι) (D : Z.Opens) [IsIso (p ∣_ D)]
    (hd : Set.range (j ≫ q ≫ p) ⊆ (D : Set Z)) :
    ∃ (P : Projected qbar (Fin k ⊕ Fin r)) (n m : ℕ)
      (H : Fin 1 → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin 1 → Bool → Fin n → Fin m → Fin m → MvPolynomial (Fin k ⊕ Fin 1) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C ∧
      ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔
        ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
          (∀ i, z.eval (baseCoords l (j ≫ i₀) i) = x i) ∧ ∀ j, z.eval (b j) = y j := by
  apply affine_matrix l hl π W hw b hb j i₀ q hc hne
  intro z z' he
  apply normalization_locus_pt j q p D hd z z'
  apply Scheme.pt.ext
  apply (cancel_mono ι).mp
  rw [hi] at he
  change (z.hom ≫ j ≫ q ≫ p) ≫ ι = (z'.hom ≫ j ≫ q ≫ p) ≫ ι
  simp only [Category.assoc]
  exact congrArg Scheme.pt.hom he

#print axioms normalization_matrix
end
end Positive
