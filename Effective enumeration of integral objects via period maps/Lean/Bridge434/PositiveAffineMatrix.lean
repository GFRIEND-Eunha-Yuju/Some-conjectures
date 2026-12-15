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

theorem affine_matrix (l : Fin k → U) (hl : Subring.closure (Set.range l) = ⊤)
    (π : X ⟶ Sp qbar) [LocallyOfFiniteType π]
    (W : X.Opens) (hw : IsCompact (W : Set X))
    (b : Fin r → X.Raw) (hb : ∀ i, X.RegOn W (b i))
    (j : X ⟶ T) [Mono j] (i₀ : T ⟶ Sp (qbar ⊗[ℤ] U)) [IsFinite i₀]
    (q : T ⟶ N) [IsFinite q] [Etale q]
    (hc : (j ≫ i₀) ≫ Sp.map
      (Algebra.TensorProduct.includeLeft : qbar →ₐ[ℤ] qbar ⊗[ℤ] U).toRingHom = π)
    (hne : ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W)
    (hf : ∀ z z' : X.pt qbar, (j ≫ i₀).pt z = (j ≫ i₀).pt z' →
      (j ≫ q).pt z = (j ≫ q).pt z') :
    ∃ (P : Projected qbar (Fin k ⊕ Fin r)) (n m : ℕ)
      (H : Fin 1 → Projected qbar (Fin k ⊕ Fin r ⊕ Fin n ⊕ Fin n))
      (C : Fin 1 → Bool → Fin n → Fin m → Fin m → MvPolynomial (Fin k ⊕ Fin 1) qbar),
      0 < n ∧ MatrixTest (RingHom.id qbar) P H C ∧
      ∀ x y, P.Holds (RingHom.id qbar) (Sum.elim x y) ↔
        ∃ z : X.pt qbar, π.pt z = Sp.pt (RingHom.id qbar) ∧ z.support ∈ W ∧
          (∀ i, z.eval (baseCoords l (j ≫ i₀) i) = x i) ∧ ∀ j, z.eval (b j) = y j := by
  letI : Algebra (qbar ⊗[ℤ] U) Γ(T, ⊤) := (Spec.preimage (T.isoSpec.inv ≫ i₀)).hom.toAlgebra
  letI : Algebra Γ(N, ⊤) Γ(T, ⊤) :=
    (Spec.preimage (T.isoSpec.inv ≫ q ≫ N.isoSpec.hom)).hom.toAlgebra
  obtain ⟨h1,h2,h3⟩ := affine_normalization_algebras i₀ q
  apply raw_matrix (A := Γ(N, ⊤)) l hl π W hw (baseCoords l (j ≫ i₀)) b
    (baseCoords_reg _ _ W) hb (j ≫ T.isoSpec.hom) hne
  · intro z hz _
    obtain ⟨x,hx,he⟩ := baseCoords_eval l (j ≫ i₀) π hc z hz
    exact ⟨x,hx,(normalization_point_base j i₀ z).trans he⟩
  intro z z' hz hz' _ _ he
  have ht := hf z z' (baseCoords_ext l hl (j ≫ i₀) π hc z z' hz hz' he)
  constructor
  · refine (normalization_point_cover j q z).trans (Eq.trans ?_
      (normalization_point_cover j q z').symm)
    simp only [Scheme.pt.pt_comp] at ht ⊢
    rw [ht]
  intro heq
  have e := normalization_point_injective (D := qbar) j heq
  rw [e]
  exact fun _ => rfl

#print axioms affine_matrix
end
end Positive

