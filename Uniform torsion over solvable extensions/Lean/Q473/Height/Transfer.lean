import Q473.Height.Assembly
import Q473.Height.FixedField
import Q473.Height.RationalHeight

/-!
# Explicit interface to the fixed-target specialization of the relative theorem

The input below retains the determinant, field cost, relative degree and
ramification term. It is an external hypothesis. The OAI development and
the present files are on separate Lean toolchains.
-/

open Filter Module

namespace Q473.Height.Atlas

variable {P F k V A I D : Type} [Field F] [CharZero F] [Field k] [NumberField k]
    [Fintype I] [DecidableEq I] [Fintype A] [Nonempty A]
    (atlas : Atlas P F k V A I D)

/-- The instance of the external theorem at the given source and target.
The arithmetic data are fixed throughout. -/
def RelativeInput : Prop :=
  ∀ (l : Ultrafilter ℕ) (ev : F → ℕ → k),
    IsEval (l : Filter ℕ) ev →
    (∃ r : ℕ, ∀ _i : ℕ, Module.finrank k k ≤ r) →
    ∀ H : ℕ → ℝ, Tendsto H (l : Filter ℕ) atTop →
    (∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧
      ∀ C : ℝ → ℝ, ∀ᶠ i in (l : Filter ℕ), C (r i) * atlas.cost (r i) ≤ H i) →
    (∀ x, ∃ C : ℝ, ∀ᶠ i in (l : Filter ℕ), atlas.scalarHeight (ev x i) ≤ C * H i) →
    ∀ (basis : Basis I F Ω[F⁄ℚ]) (f : A → I → F), (∀ a j, f a j ≠ 0) →
    ∀ J : A → F, (∀ a, J a = basis.det
      (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ F (f a j))) →
    (∀ a, J a ≠ 0) → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in (l : Filter ℕ), ∀ sel : V → A,
        (∑ᶠ v, atlas.weight v * (Real.log (atlas.abv v (ev (J (sel v)) i)) -
          atlas.penalty v (fun j => ev (f (sel v) j) i))) ≤ fixedFieldCharge k + ε * H i

theorem fixed_of_relative {admissible : P → Prop}
    (facts : atlas.LocalFacts admissible) (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, atlas.jac a = basis.det
      (fun j => (atlas.unitFn a j)⁻¹ • KaehlerDifferential.D ℚ F (atlas.unitFn a j)))
    (external : atlas.RelativeInput) : atlas.FixedFieldJacobian := by
  intro l u heval hlim hcost hgrowth ε hε
  have h := external l (fun x i => atlas.eval x (u i)) heval
    ⟨1, fun _ => fixed_field_degree k⟩ (fun i => atlas.height (u i)) hlim hcost hgrowth
    basis atlas.unitFn facts.unit_ne atlas.jac determinant facts.jac_ne ε hε
  filter_upwards [h] with i hi
  intro sel
  have hs := hi sel
  rw [fixed_field_charge_zero, zero_add] at hs
  exact hs

/-- The non-density implication with the determinant explicitly specified. -/
theorem not_dense_of_relative [Countable F] [Finite D]
    {X : Type*} [TopologicalSpace X] [IrreducibleSpace X] [Nontrivial X]
    (point : P → X) (closedPoint : ∀ p, IsClosed ({point p} : Set X))
    (northcott : ∀ B : ℝ, {p | atlas.height p ≤ B}.Finite)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty)
    (facts : atlas.LocalFacts (fun p => point p ∈ U))
    (basis : Basis I F Ω[F⁄ℚ])
    (determinant : ∀ a, atlas.jac a = basis.det
      (fun j => (atlas.unitFn a j)⁻¹ • KaehlerDifferential.D ℚ F (atlas.unitFn a j)))
    (external : atlas.RelativeInput)
    (badLocus : F → Set X) (closed : ∀ x, IsClosed (badLocus x))
    (proper : ∀ x, badLocus x ≠ Set.univ)
    (regular : RegularEval (fun x p => point p ∉ badLocus x) atlas.eval)
    (presentations : ∀ x, HomogeneousHeightData atlas.weight atlas.projectiveLog
      (fun p => atlas.scalarHeight (atlas.eval x p)) (fun p => point p ∉ badLocus x)) :
    ¬ DenseRange point :=
  atlas.not_dense point closedPoint northcott hU hne facts
    (atlas.fixed_of_relative facts basis determinant external) badLocus closed proper regular
    (rational_height_growth atlas.weight atlas.projectiveLog
      (fun x p => atlas.scalarHeight (atlas.eval x p)) (fun x p => point p ∉ badLocus x)
      facts.weight_nonneg presentations)

end Q473.Height.Atlas
