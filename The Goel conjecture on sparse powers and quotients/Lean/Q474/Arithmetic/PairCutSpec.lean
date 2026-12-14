import Q474.Arithmetic.EmbeddedMerge
import Q474.Arithmetic.SimpleTransfer
import Q474.Arithmetic.MergedDegree

namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode Q474.Geometry
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective
open scoped Classical NumberField
noncomputable section

theorem can_pair_coordinates :
    Can (INPUT u : QuotientInput, ALL _ : ∃ t, pairCoordinates u = Part.some t,
      FIND t, pairCoordinates u = Part.some t) := by
  apply can_iff_partrec.mpr
  refine ⟨pairCoordinates,pairCoordinates_partrec,?_⟩
  rintro u ⟨t,h⟩
  exact ⟨t,Part.eq_some_iff.mp h,h⟩

def nonzeroSeries {K : Type} [Field K] (F : List (List K × K)) :=
  F.filter fun t => decide (t.2 ≠ 0)

theorem nonzeroSeries_ne {K : Type} [Field K] (F : List (List K × K)) :
    ∀ t ∈ nonzeroSeries F, t.2 ≠ 0 :=
  fun _ ht => of_decide_eq_true (List.mem_filter.mp ht).2

theorem nonzeroSeries_eval {K : Type} [Field K] (F : List (List K × K)) (n : ℕ) (hn : 0 < n) :
    seriesValue F n = seriesValue (nonzeroSeries F) n := by
  unfold nonzeroSeries
  induction F with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : t.2 = 0
    · simpa [seriesValue,h,zero_pow hn.ne'] using ih
    · simp only [List.filter_cons,decide_eq_true h,if_true,seriesValue,List.map_cons,List.sum_cons]
      exact congrArg (_ + ·) ih

structure MarkedPair (input : QuotientInput) where
  p : CodedPair.{0} input
  z : 𝓞 p.K
  hz : z ≠ 0
  hr : Represents p.a input.2.1 (z : p.K)

def PairCutSpec {input : QuotientInput} (q : MarkedPair input) (extra : Prop) (r M : ℕ) : Prop :=
  PairClassCut q.z (clearedTerms (decodedTerms q.p.F) 1 r) (clearedTerms (decodedTerms q.p.G) 1 r) M ∧
    (extra → termDegree (decodedTerms q.p.G) = 0 → ∀ N ≥ M,
      ClassCuts (placeSupport q.z) (decodedTerms q.p.F) (decodedTerms q.p.G) r N)

theorem PairClassCut.mono {K : Type} [Field K] [NumberField K] {z : 𝓞 K}
    {F G : List (K × Polynomial K)} {A M : ℕ} (h : PairClassCut z F G A) (ha : A ≤ M) :
    PairClassCut z F G M :=
  ⟨h.1.trans ha,fun hg m hm => h.2.1 hg m (ha.trans hm),
    fun hd m hn hx => (h.2.2 hd m hn hx).trans_le ha⟩

end
end Q474.Arithmetic.StackField
