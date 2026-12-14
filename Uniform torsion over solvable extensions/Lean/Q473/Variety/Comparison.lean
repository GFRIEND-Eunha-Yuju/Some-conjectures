import Q473.Variety.Complex
import Q473.Variety.Torus

/-! The analytic input is an explicit torus uniformisation on complex points. -/

noncomputable section
namespace Q473.Variety.AbelianVariety

open Q473.Main

variable {K : Type} [Field K] (A : AbelianVariety K)

theorem division_card_of_uniformisation (ι : AlgebraicClosure K →+* ℂ)
    (e : A.ComplexPoints ι ≃+ (Fin (2 * A.dim) → Additive Circle))
    (n : ℕ) (hn : 0 < n) :
    Finite ↥(division A.Points n) ∧
      Nat.card ↥(division A.Points n) ≤ n ^ (2 * A.dim) :=
  division_card_of_torus (2 * A.dim) (e.toAddMonoidHom.comp (A.toComplex ι))
    (e.injective.comp (A.toComplex_injective ι)) n hn

end Q473.Variety.AbelianVariety
