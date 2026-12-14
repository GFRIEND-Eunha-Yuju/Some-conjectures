import Mathlib
import Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveSeparatingTranscendental

/-!
# The dimension of differentials in characteristic zero

For any transcendence basis the remaining extension is separable. The
transported basis of differentials from the Nyll library consequently has
the same indexing set as the transcendence basis, even for infinite rank.
-/

namespace Q476.GeomDifferentialRank

open KaehlerDifferential
open AlgebraicCurves.FunctionFields.Proofs.IsCurveOver_exists_separating_transcendental.AlgebraicCurve

variable (K E : Type*) [Field K] [CharZero K] [Field E] [Algebra K E]

theorem rank_eq_trdeg : Module.rank E Ω[E⁄K] = Algebra.trdeg K E := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K E
  let F := IntermediateField.adjoin K (Set.range ((↑) : s → E))
  have : CharZero F := by
    constructor
    intro m n h
    have hK : (m : K) = (n : K) := (algebraMap K F).injective
      (by simpa only [map_natCast] using h)
    exact Nat.cast_injective hK
  have : Algebra.IsAlgebraic F E := hs.isAlgebraic_field
  have : Algebra.IsSeparable F E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact (kaehlerOfSeparatingTranscendentalBasis hs.1).mk_eq_rank''.symm.trans
    hs.cardinalMk_eq_trdeg

theorem finrank_eq {n : ℕ} (h : Algebra.trdeg K E = n) :
    Module.finrank E Ω[E⁄K] = n := by
  rw [Module.finrank, rank_eq_trdeg K E, h, Cardinal.toNat_natCast]

theorem finrank_eq_one (h : Algebra.trdeg K E = 1) :
    Module.finrank E Ω[E⁄K] = 1 :=
  finrank_eq K E (n := 1) (by simpa only [Nat.cast_one] using h)

theorem finrank_eq_two (h : Algebra.trdeg K E = 2) :
    Module.finrank E Ω[E⁄K] = 2 :=
  finrank_eq K E (n := 2) (by norm_num; exact h)

end Q476.GeomDifferentialRank
