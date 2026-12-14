import Q476.ClosureRatio
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveAlgClosed

namespace Q476.Algo
open MvPolynomial AlgebraicCurve
open scoped IntermediateField
attribute [local instance] MvPolynomial.gradedAlgebra

theorem isCurveOver_of_trdeg_one {K E : Type*} [Field K] [Field E] [Algebra K E]
    [IsAlgClosed K] [CharZero K] [Algebra.EssFiniteType K E]
    (tr : Algebra.trdeg K E = 1) : IsCurveOver K E := by
  classical
  obtain ⟨s,hs,_⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K E
  have unique : s.card = 1 := by
    have he := hs.cardinalMk_eq_trdeg
    rw [Cardinal.mk_coe_finset,tr] at he
    exact_mod_cast he
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp unique
  have hx : Transcendental K x := by
    have ind := hs.1
    have eq : ((↑) : ↥({x} : Finset E) → E) = fun _ => x :=
      funext fun y => Finset.mem_singleton.mp y.property
    rw [eq] at ind
    exact (algebraicIndependent_unique_type_iff (ι := ↥({x} : Finset E))).mp ind
  have alg : Algebra.IsAlgebraic K⟮x⟯ E := by
    have h := hs.isAlgebraic_field
    have hr : Set.range ((↑) : ↥({x} : Finset E) → E) = {x} := by
      ext y
      constructor
      · rintro ⟨z, rfl⟩
        exact Finset.mem_singleton.mp z.property
      · intro hy
        exact ⟨⟨y, Finset.mem_singleton.mpr hy⟩, rfl⟩
    rw [hr] at h
    exact h
  have ess : Algebra.EssFiniteType K⟮x⟯ E := Algebra.EssFiniteType.of_comp K K⟮x⟯ E
  have fin : FiniteDimensional K⟮x⟯ E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact isCurveOver_of_isAlgClosed_of_transcendental x hx

theorem ratio_curve {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {d : ℕ}
    (J : Ideal (MvPolynomial (Fin d) K)) [J.IsPrime]
    (hj : J.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (i : Fin d) (hi : GeomPencilSpace.image J (X i) ≠ 0)
    (tr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ J) = 2) :
    let E := IntermediateField.adjoin K (Set.range fun j =>
      GeomPencilSpace.image J (X j) / GeomPencilSpace.image J (X i))
    Algebra.EssFiniteType K E ∧ IsCurveOver K E := by
  have dim := ratio_trdeg J hj i hi 1 (by rw [tr, Nat.cast_one, one_add_one_eq_two])
  rw [Nat.cast_one] at dim
  exact ⟨inferInstance, isCurveOver_of_trdeg_one dim⟩

end Q476.Algo
