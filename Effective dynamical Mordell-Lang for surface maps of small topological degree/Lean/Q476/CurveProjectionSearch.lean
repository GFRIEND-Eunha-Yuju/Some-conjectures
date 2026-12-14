import Q476.CurveGenusZeroAut

/-! Search for an affine coordinate. One evaluation, at any available
place, suffices to test whether a function is constant. -/

namespace Q476.CurveProjectionSearch

open AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsCurveOver K F] [IsAlgClosed K] [Algebra.EssFiniteType K F]

theorem nonconstant_iff (v : Place K F) (t : F) :
    t ≠ algebraMap K F ((CurvePlaceProjection.eval t v).getD 0) ↔
      Transcendental K t := by
  constructor
  · intro h alg
    have mem : t ∈ algebraicClosure K F := mem_algebraicClosure_iff.mpr alg
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure K F)] at mem
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp mem
    apply h
    rw [← hc, CurvePlaceProjection.eval_of_value (v.hasValue_algebraMap c)]
    rfl
  · intro trans eq
    exact trans (eq.symm ▸ isAlgebraic_algebraMap _)

variable [DecidableEq F] [DecidableEq K]

def check (σ : F ≃ₐ[K] F) (value : F → Option K) (p : F × K × K) : Bool :=
  decide (p.2.1 ≠ 0 ∧ p.1 ≠ algebraMap K F ((value p.1).getD 0) ∧
    σ p.1 = algebraMap K F p.2.1 * p.1 + algebraMap K F p.2.2)

def find (σ : F ≃ₐ[K] F) (hg : genusFF K F ≠ 1)
    (enumerate : ℕ → F × K × K) (complete : Function.Surjective enumerate)
    (value : F → Option K) (evaluates : ∃ v : Place K F, ∀ t, value t = CurvePlaceProjection.eval t v) :
    {p : F × K × K // p.2.1 ≠ 0 ∧ Transcendental K p.1 ∧
      σ p.1 = algebraMap K F p.2.1 * p.1 + algebraMap K F p.2.2} := by
  have halts : ∃ n, check σ value (enumerate n) = true := by
    obtain ⟨v, hv⟩ := evaluates
    obtain ⟨t, ht, _, a, b, ha, law⟩ :=
      CurveGenusZeroAut.finite_affine_of_genus_ne_one σ hg
    obtain ⟨n, hn⟩ := complete (t, a, b)
    refine ⟨n, ?_⟩
    rw [hn, check, decide_eq_true_eq]
    exact ⟨ha, by rw [hv]; exact (nonconstant_iff v t).mpr ht, law⟩
  refine ⟨enumerate (Nat.find halts), ?_⟩
  obtain ⟨v, hv⟩ := evaluates
  have passed := Nat.find_spec halts
  rw [check, decide_eq_true_eq, hv, nonconstant_iff] at passed
  exact passed

end Q476.CurveProjectionSearch
