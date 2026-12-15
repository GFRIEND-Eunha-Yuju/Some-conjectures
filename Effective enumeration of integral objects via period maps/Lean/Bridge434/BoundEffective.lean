import DiscrBound
import BoundDenomEff
import BoundMatrixEff
import BoundPairEff

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 450000

theorem coeff_computable : Computable Arith.inputDiscrBound := by
  have pre := companionTraceBound_computable.comp
    (Computable.id.pair codeDenominator_computable)
  have eq : (fun x : List (ℤ × ℕ) =>
      Arith.companionTraceBound (OAI.NumberTheory.Transcendence.Effective.decodeCoeff x)
        (Arith.codeDenominator x : ℚ)) = Arith.inputDiscrBound := by
    funext x
    unfold Arith.inputDiscrBound
    apply congrArg (fun p => Arith.companionTraceBound p (Arith.codeDenominator x : ℚ))
    rfl
  rw [← eq]
  exact pre

theorem inputBound_computable : Computable inputBound := by
  have first : Computable (fun u : Input => u.1.1) :=
    Computable.fst.comp Computable.fst
  exact coeff_computable.comp first

/-- The solver now consumes the unaugmented finite input. No external
discriminant, clearing denominator or prescribed integer is needed. -/
theorem rational_cut_computable :
    ∃ g : Input →. Cut, Partrec g ∧
      ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X → P.ε = 1 →
      (∀ y : P.Y.pt (AlgebraicClosure P.K), P.hKD.height y = P.hA.height y) →
      P.D.support = ⊥ →
      (∃ c : Solvers.Homogeneous P.π P.D.support, P.contact = Sum.inr c ∧ 1 ∈ c.equations) →
        ∃ e ∈ g u, ∃ p : Patch P.π,
        P.patches[e.1]? = some p ∧
        IsClosed (P.exception α p e.2) ∧ P.exception α p e.2 ≠ Set.univ ∧
        ∀ y : sp P.K ⟶ P.X, y ≫ P.π = 𝟙 _ →
          supp (spMap (algebraMap P.K (AlgebraicClosure P.K)) ≫ y) ∈ P.exception α p e.2 := by
  obtain ⟨f, hf, h⟩ := rational_cut_input_bound
  exact ⟨fun u => f (u, -1 - (inputBound u : ℤ)),
    hf.comp (parameter_computable inputBound inputBound_computable), h⟩

#print axioms inputBound_computable
#print axioms rational_cut_computable

end Q478.External
