import Q473.Variety.Spec

/-! Geometric points and the order of a finite étale scheme over a field. -/

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety
open scoped TensorProduct
namespace Q473.Division

variable {K : Type} [Field K]

/-- The action of the ground field on global sections, through the structure morphism. -/
@[instance_reducible] def finiteEtaleAlgebra (Y : Over (Spec (.of K))) : Algebra K Γ(Y.left, ⊤) :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop).hom.toAlgebra

def finiteEtaleOrder (Y : Over (Spec (.of K))) : ℕ :=
  letI := finiteEtaleAlgebra Y
  Module.finrank K Γ(Y.left, ⊤)

/-- After extending scalars the algebra is a product of copies of the algebraic
closure, one for each point. The base change preserves its dimension. -/
private theorem etale_algHom_card (R : Type) [CommRing R] [Algebra K R]
    [Module.Finite K R] [Algebra.Etale K R] :
    Nat.card (R →ₐ[K] AlgebraicClosure K) = Module.finrank K R := by
  let L := AlgebraicClosure K
  let S := L ⊗[K] R
  have : IsArtinianRing S := isArtinian_of_tower L inferInstance
  let := Fintype.ofFinite (PrimeSpectrum S)
  let e := Algebra.FormallyEtale.equivPiOfIsSepClosed L S
  calc
    Nat.card (R →ₐ[K] L) = Nat.card (S →ₐ[L] L) :=
      Nat.card_congr (Algebra.TensorProduct.liftEquivRight K L R L)
    _ = Nat.card (PrimeSpectrum S) :=
      Nat.card_congr (Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum L S)
    _ = Module.finrank L (PrimeSpectrum S → L) := by
      rw [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
    _ = Module.finrank L S := e.toLinearEquiv.finrank_eq.symm
    _ = Module.finrank K R := Module.finrank_baseChange

private def affineGeometricPoints (Y : Over (Spec (.of K))) [IsAffine Y.left]
    (φ : CommRingCat.of K ⟶ Γ(Y.left, ⊤))
    (hφ : Y.left.toSpecΓ ≫ Spec.map φ = Y.hom) :
    (geometricSpec K ⟶ Y) ≃
      {a : (geometricSpec K).left ⟶ Spec Γ(Y.left, ⊤) //
        a ≫ Spec.map φ = (geometricSpec K).hom} where
  toFun x := ⟨x.left ≫ Y.left.toSpecΓ, by rw [Category.assoc, hφ, x.w]⟩
  invFun a := Over.homMk (a.val ≫ inv Y.left.toSpecΓ) (by
    rw [← hφ, Category.assoc, IsIso.inv_hom_id_assoc]
    exact a.property)
  left_inv x := by
    ext1
    change (x.left ≫ Y.left.toSpecΓ) ≫ inv Y.left.toSpecΓ = _
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  right_inv a := by
    apply Subtype.ext
    change (a.val ≫ inv Y.left.toSpecΓ) ≫ Y.left.toSpecΓ = _
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- For a finite étale scheme over a field the geometric cardinality equals
the dimension of the algebra of global sections. -/
theorem finite_etale_order (Y : Over (Spec (.of K))) [IsFinite Y.hom] [Etale Y.hom] :
    Nat.card (geometricSpec K ⟶ Y) = finiteEtaleOrder Y := by
  have : IsAffine Y.left := isAffine_of_isAffineHom Y.hom
  let φ := (Scheme.ΓSpecIso (.of K)).inv ≫ Y.hom.appTop
  have hφ : Y.left.toSpecΓ ≫ Spec.map φ = Y.hom := by
    unfold φ
    rw [Spec.map_comp, ← Category.assoc,
      ← Scheme.toSpecΓ_naturality, Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  have he : Spec.map φ = inv Y.left.toSpecΓ ≫ Y.hom := by
    rw [← hφ, IsIso.inv_hom_id_assoc]
  have hf : IsFinite (Spec.map φ) := by rw [he]; infer_instance
  have ht : Etale (Spec.map φ) := by rw [he]; infer_instance
  let := finiteEtaleAlgebra Y
  have : Module.Finite K Γ(Y.left, ⊤) := (IsFinite.SpecMap_iff φ).mp hf
  have : Algebra.Etale K Γ(Y.left, ⊤) :=
    (HasRingHomProperty.Spec_iff (P := @Etale) (φ := φ)).mp ht
  let e := Spec.homEquivAlgHom (R := K) (A := ↥Γ(Y.left, ⊤)) (B := AlgebraicClosure K)
  exact (Nat.card_congr ((affineGeometricPoints Y φ hφ).trans e)).trans
    (etale_algHom_card (K := K) Γ(Y.left, ⊤))

end Q473.Division
