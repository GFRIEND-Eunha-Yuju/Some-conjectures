import Q476.GeometricFormula

/-! A universal finite check at geometric points. Only the field of
coefficients is used by the test, even when correctness is interpreted
over a larger algebraically closed field. -/

namespace Q476.Algo

variable {σ : Type} [DecidableEq σ] {K : Type*} [Field K] [DecidableEq K]
  [CharZero K] [Encodable K]

def verifyImplication (F G : DNF σ K) : Bool :=
  !(GeometricSearch.sat (DNF.inter F (DNF.compl G)))

theorem verifyImplication_iff {L : Type*} [Field L] [Algebra K L] [IsAlgClosed L]
    (F G : DNF σ K) :
    verifyImplication F G = true ↔
      ¬ ∃ x : σ → L, ∃ c ∈ DNF.inter F (DNF.compl G), GeometricSearch.HoldsOver c x := by
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> simp
  rw [verifyImplication, neg, GeometricSearch.sat_iff (L := L)]

theorem verifyImplication_sound (F G : DNF σ K) (valid : verifyImplication F G = true)
    (x : σ → K) (source : DNF.Holds F x) : DNF.Holds G x := by
  by_contra h
  obtain ⟨c, hc, hz, hn⟩ :=
    (DNF.holds_inter F (DNF.compl G) x).mpr ⟨source, (DNF.holds_compl G x).mpr h⟩
  have value (p : PolyExpr σ K) :
      MvPolynomial.aeval (algebraMap K (AlgebraicClosure K) ∘ x) p.toMv =
        algebraMap K (AlgebraicClosure K) (p.value x) := by
    induction p <;> simp [PolyExpr.toMv, PolyExpr.value, *]
  apply (verifyImplication_iff (L := AlgebraicClosure K) F G).mp valid
  refine ⟨algebraMap K (AlgebraicClosure K) ∘ x, c, hc, ?_, ?_⟩
  · intro p hp
    rw [value, hz p hp, map_zero]
  · intro p hp
    rw [value]
    intro eq
    apply hn p hp
    apply (algebraMap K (AlgebraicClosure K)).injective
    rw [map_zero]
    exact eq

end Q476.Algo
