import Mathlib
import Q473.Group.OrbitLine
import Q473.Group.Degree

/-! # A uniform eigenline from a vector rational over a solvable extension -/

namespace Q473.GroupTheory

variable {G α k : Type*} [Group G] [Finite G]
    [Fintype α] [DecidableEq α] [Nonempty α] [Field k] [Finite k]

/-- A vector fixed by a derived subgroup gives a common eigenline
after passing to a bounded-index subgroup and extending the coefficient field
by at most the dimension. Both bounds are independent of the characteristic. -/
theorem finite_field_line_of_derived_fix (A : G →* Matrix α α k)
    (x : α → k) (hx : x ≠ 0) (h : ℕ)
    (hfix : ∀ g ∈ Subgroup.derivedSeries G h, (A g).mulVec x = x)
    (n : ℕ) (hdim : Fintype.card α ≤ n) :
    ∃ H : Subgroup G, H.index ≤ solvableLineBound n ∧
      ∃ L : IntermediateField k (AlgebraicClosure k), FiniteDimensional k L ∧
        Module.finrank k L ≤ Fintype.card α ∧
        ∃ w : α → L, w ≠ 0 ∧ ∀ g ∈ H, ∃ a : L,
          ((A g).map (algebraMap k L)).mulVec w = a • w := by
  classical
  let B : G →* Matrix α α (AlgebraicClosure k) :=
    ((algebraMap k (AlgebraicClosure k)).mapMatrix).toMonoidHom.comp A
  let ρ : G →* Module.End (AlgebraicClosure k) (α → AlgebraicClosure k) :=
    { toFun := fun g => (B g).mulVecLin
      map_one' := by rw [map_one, Matrix.mulVecLin_one] <;> rfl
      map_mul' := fun g h => by rw [map_mul, Matrix.mulVecLin_mul] <;> rfl }
  let π : G →* ((α → AlgebraicClosure k) ≃ₗ[AlgebraicClosure k] (α → AlgebraicClosure k)) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv
      (AlgebraicClosure k) (α → AlgebraicClosure k)).toMonoidHom.comp ρ.toHomUnits
  have hx' : (algebraMap k (AlgebraicClosure k)) ∘ x ≠ 0 := by
    intro hz
    apply hx
    funext a
    apply (algebraMap k (AlgebraicClosure k)).injective
    rw [Pi.zero_apply, map_zero]
    exact congrFun hz a
  have hfix' : ∀ g ∈ Subgroup.derivedSeries G h,
      π g ((algebraMap k (AlgebraicClosure k)) ∘ x) = (algebraMap k (AlgebraicClosure k)) ∘ x := by
    intro g hg
    funext a
    exact ((algebraMap k (AlgebraicClosure k)).map_mulVec (A g) x a).symm.trans
      (congrArg (algebraMap k (AlgebraicClosure k)) (congrFun (hfix g hg) a))
  letI : Finite (orbitSpanAction π ((algebraMap k (AlgebraicClosure k)) ∘ x)).range :=
    Finite.of_surjective _ (orbitSpanAction π _).rangeRestrict_surjective
  obtain ⟨H, _, hindex, v, hv, _, heigen⟩ :=
    bounded_eigenline_of_derived_fix π _ hx' h hfix' n (by rw [Module.finrank_pi]; exact hdim)
  have hweight : ∀ g : H, ∃ a : AlgebraicClosure k,
      ((A g).map (algebraMap k (AlgebraicClosure k))).mulVec v = a • v :=
    fun g => heigen g g.property
  choose χ hχ using hweight
  obtain ⟨hdegree, ψ, _, w, hw, hline⟩ :=
    weightField_degree_and_descent (fun g : H => A g) χ v hv hχ
  refine ⟨H, hindex, IntermediateField.adjoin k (Set.range χ), ?_, hdegree,
    w, hw, fun g hg => ⟨ψ ⟨g, hg⟩, hline ⟨g, hg⟩⟩⟩
  exact IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)

end Q473.GroupTheory
