import Q476.AlgoChartSearch
import Q476.AlgoChartAlgebra
import Q476.AlgoJetCover
import Q476.UniformJet

/-! The proposed atlas and the jet order are enumerated together. The input
promises concern only the original equations and the rational tuple. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

noncomputable abbrev coordinateMap := Ideal.Quotient.mk (equationIdeal E)

structure InputValid : Prop where
  prime : (equationIdeal E).IsPrime
  graded : (equationIdeal E).IsHomogeneous (homogeneousSubmodule (Fin d) K)
  generic : classes (coordinateMap E) F ≠ 0
  degree : ∃ m, ∀ i, (F i).toMv.IsHomogeneous m

theorem atlas_halts (h : InputValid E F) :
    ∃ n, accepts E F (checkCover E F) n = true := by
  letI : (equationIdeal E).IsPrime := h.prime
  obtain ⟨m, degree⟩ := h.degree
  refine search_halts E F (checkCover E F) (coordinateMap E)
    (cone_presentation E _ (equation_ker E))
    (homogeneous_local F (coordinateMap E) Ideal.Quotient.mk_surjective
      (by rw [coordinateMap, equation_ker]; exact h.graded) h.generic degree) ?_
  intro charts covers
  obtain ⟨N, uniform⟩ := uniform_denominator (AlgebraicClosure K) E F
  refine ⟨N, (checkCover_iff E F N charts).mpr ?_⟩
  rintro x hx ⟨j, jet⟩
  obtain ⟨v, factor⟩ := cone_factor E x hx
  obtain ⟨u, hu, div⟩ := uniform x j jet
  have regular := regular_of_denominator E F (coordinateMap E) (equation_ker E)
    x v factor j u hu div
  obtain ⟨G, hG, i, hi⟩ := covers (RingHom.ker v) regular
  refine ⟨G, hG, i, ?_⟩
  rw [← factor]
  exact hi

/-- Only the finite equations, original tuple, and arithmetic of K are evaluated. -/
def atlas (h : InputValid E F) : List (Fin d → PolyExpr (Fin d) K) :=
  search E F (checkCover E F) (atlas_halts E F h)

theorem atlas_homogeneous (h : InputValid E F) :
    ∀ G ∈ atlas E F h, ∃ n, ∀ i, (G i).toMv.IsHomogeneous n :=
  (search_spec E F (checkCover E F) (atlas_halts E F h)).1

theorem atlas_valid (h : InputValid E F) :
    ∀ G ∈ atlas E F h, Cross (classes (coordinateMap E) F) (classes (coordinateMap E) G) := by
  letI : (equationIdeal E).IsPrime := h.prime
  intro G hG
  exact (check_iff E F (coordinateMap E) (cone_presentation E _ (equation_ker E)) G).mp
    ((search_spec E F (checkCover E F) (atlas_halts E F h)).2.1 G hG)

/-- On the geometric cone, the union of the computed chart domains is
exactly the locus on which one original coordinate divides all the rest locally. -/
theorem atlas_domain (h : InputValid E F) (x : Fin d → AlgebraicClosure K)
    (hx : ∀ q ∈ E, aeval x q.toMv = 0)
    (v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* AlgebraicClosure K)
    (factor : ∀ P, v (coordinateMap E P) = aeval x P) :
    (∃ G ∈ atlas E F h, ∃ i, aeval x (G i).toMv ≠ 0) ↔
      RegularAt (classes (coordinateMap E) F) (RingHom.ker v) := by
  constructor
  · rintro ⟨G, hG, i, hi⟩
    apply (atlas_valid E F h G hG).regularAt _ i
    rw [← factor] at hi
    exact hi
  · intro regular
    obtain ⟨N, tested⟩ := (search_spec E F (checkCover E F) (atlas_halts E F h)).2.2
    exact (checkCover_iff E F N _).mp tested x hx
      (jet_of_regular E F (coordinateMap E) Ideal.Quotient.mk_surjective
        (equation_ker E) N x v factor regular)

end Q476.Algo.LocalCharts
