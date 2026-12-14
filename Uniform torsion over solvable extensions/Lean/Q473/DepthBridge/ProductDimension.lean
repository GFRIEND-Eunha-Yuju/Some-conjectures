import Q473.DepthBridge.ProductGeometry
import Q473.Variety.Exact

noncomputable section
namespace Q473.DepthBridge
open Q473.Variety Q473.Main

private def divisionProduct {P A B : Type} [AddCommGroup P] [AddCommGroup A] [AddCommGroup B]
    (e : P ≃+ (A × B)) (n : ℕ) :
    ↥(division P n) ≃ (↥(division A n) × ↥(division B n)) where
  toFun x := by
    have h : n • e x.val = 0 := by
      rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]
    exact (⟨(e x.val).1, congrArg Prod.fst h⟩, ⟨(e x.val).2, congrArg Prod.snd h⟩)
  invFun x := ⟨e.symm (x.1.val,x.2.val), by
    change n • e.symm (x.1.val,x.2.val) = 0
    rw [← map_nsmul]
    have h : n • (x.1.val, x.2.val) = (0 : A × B) := Prod.ext x.1.property x.2.property
    rw [h, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := by
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst (e.apply_symm_apply (x.1.val,x.2.val)))
    · exact Subtype.ext (congrArg Prod.snd (e.apply_symm_apply (x.1.val,x.2.val)))

/-- Recover additivity of dimension from geometric two-torsion. -/
theorem product_dim {K : Type} [Field K] (A B P : AbelianVariety K)
    (e : P.Points ≃+ (A.Points × B.Points))
    (comparison : ∀ C : AbelianVariety K, ∃ ι : AlgebraicClosure K →+* ℂ,
      Nonempty (C.ComplexPoints ι ≃+ (Fin (2*C.dim) → Additive Circle))) :
    P.dim = A.dim + B.dim := by
  have card (C : AbelianVariety K) : Nat.card ↥(division C.Points 2) = 2 ^ (2 * C.dim) := by
    obtain ⟨ι, ⟨f⟩⟩ := comparison C
    exact (C.division_card_eq ι f 2 (by decide)).2
  have h := Nat.card_congr (divisionProduct e 2)
  rw [Nat.card_prod, card P, card A, card B, ← pow_add] at h
  have exp := (pow_right_strictMono₀ (show (1 : ℕ) < 2 by decide)).injective h
  omega

end Q473.DepthBridge
