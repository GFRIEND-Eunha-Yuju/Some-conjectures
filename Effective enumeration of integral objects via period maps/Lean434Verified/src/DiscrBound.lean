import RationalCut
import Q478.ArithBoundInput

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1600000

/-- The only data used are the coefficients of the generator's minimal polynomial. -/
noncomputable def inputBound (u : Input) : ℕ := Arith.inputDiscrBound u.1.1

theorem encoded_discr_bound (u : Input) (P : Solvers.Problem) (α : P.K)
    (hu : P.Encoded α u) :
    |(NumberField.discr P.K : ℝ)| ≤ (inputBound u : ℝ) := by
  have hi : |NumberField.discr P.K| ≤ (inputBound u : ℤ) :=
    Arith.abs_discr_le_inputDiscrBound α u.1.1 hu.1.1 hu.1.2
  exact_mod_cast hi

theorem rational_cut_input_bound :
    ∃ f : Input × ℤ →. Cut, Partrec f ∧
      ∀ u (P : Solvers.Problem) (α : P.K), P.Encoded α u →
      0 < topologicalKrullDim P.X → P.ε = 1 →
      (∀ y : P.Y.pt (AlgebraicClosure P.K), P.hKD.height y = P.hA.height y) →
      P.D.support = ⊥ →
      (∃ c : Solvers.Homogeneous P.π P.D.support, P.contact = Sum.inr c ∧ 1 ∈ c.equations) →
        ∃ e ∈ f (u, -1 - (inputBound u : ℤ)), ∃ p : Patch P.π,
        P.patches[e.1]? = some p ∧
        IsClosed (P.exception α p e.2) ∧ P.exception α p e.2 ≠ Set.univ ∧
        ∀ y : sp P.K ⟶ P.X, y ≫ P.π = 𝟙 _ →
          supp (spMap (algebraMap P.K (AlgebraicClosure P.K)) ≫ y) ∈ P.exception α p e.2 := by
  obtain ⟨f, hf, h⟩ := rational_cut
  refine ⟨f, hf, ?_⟩
  intro u P α hu hd heps heights empty contact
  exact h u P α hu hd heps heights empty contact (inputBound u) (encoded_discr_bound u P α hu)

#print axioms encoded_discr_bound
#print axioms rational_cut_input_bound

end Q478.External
