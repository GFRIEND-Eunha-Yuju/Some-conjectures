import Q476.AlgoChartOrbit

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {d : ℕ}
  (E : List (PolyExpr (Fin d) K)) (F : Fin d → PolyExpr (Fin d) K)

/-- Points outside the input surface are assigned no value. -/
def rationalStep (h : InputValid E F) (p : NormalPoint K d) : Option (NormalPoint K d) :=
  if hit (fun x : NormalPoint K d => x.val) E p then projectiveStep (atlas E F h) p
  else none

theorem point_factor_iff (p : NormalPoint K d) :
    hit (fun x : NormalPoint K d => x.val) E p = true ↔
    ∃ v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K,
      ∀ P, v (coordinateMap E P) = eval p.val P := by
  rw [hit_iff]
  constructor
  · intro hp
    obtain ⟨v, factor⟩ := cone_factor E p.val (by simpa only [aeval_eq_eval] using hp)
    exact ⟨v, by simpa only [aeval_eq_eval] using factor⟩
  · rintro ⟨v, factor⟩ q hq
    have zero : coordinateMap E q.toMv = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨q, hq, rfl⟩)
    rw [← factor, zero, map_zero]

/-- The graph specification contains no proposed atlas or search bound. -/
theorem rationalStep_iff (h : InputValid E F) (p q : NormalPoint K d) :
    rationalStep E F h p = some q ↔
      ∃ v : (MvPolynomial (Fin d) K ⧸ equationIdeal E) →+* K,
        (∀ P, v (coordinateMap E P) = eval p.val P) ∧
        Represents (classes (coordinateMap E) F) v q := by
  constructor
  · intro run
    unfold rationalStep at run
    split at run
    · rename_i hp
      obtain ⟨v, factor⟩ := (point_factor_iff E p).mp hp
      exact ⟨v, factor, (atlas_step_iff E F h p q v factor).mp run⟩
    · contradiction
  · rintro ⟨v, factor, rep⟩
    rw [rationalStep, if_pos ((point_factor_iff E p).mpr ⟨v, factor⟩)]
    exact (atlas_step_iff E F h p q v factor).mpr rep

theorem rationalStep_atlas (h : InputValid E F) (P : NormalPoint K d)
    (legal : OrbitDefined (rationalStep E F h) P) :
    AtlasOnOrbit (fun x : NormalPoint K d => x.val) decode (atlas E F h)
      (rationalStep E F h) P := by
  apply computed_atlas_on_orbit E F h _ P legal
  intro n p hp
  have next := orbitPoint_next _ P legal n
  rw [Option.some.inj ((partialIterate_orbitPoint _ P legal n).symm.trans hp)] at next
  obtain ⟨v, factor, _⟩ := (rationalStep_iff E F h p _).mp next
  refine ⟨v, factor, fun q => ?_⟩
  rw [rationalStep, if_pos ((point_factor_iff E p).mpr ⟨v, factor⟩)]
  exact atlas_step_iff E F h p q v factor

end Q476.Algo.LocalCharts
