import Q474.Arithmetic.CodedPower
import Q474.Arithmetic.FromCounts

/-! Arithmetic hypotheses sufficient for the exact power report and its
root witnesses. Each nonzero class is split over the ground field, with
geometric branch counts in a possibly larger field. -/
namespace Q474.Arithmetic.StackField
open Q474.Decision Q474.Decision.FieldCode IsDedekindDomain
noncomputable section

variable {K A E : Type*} [Field K] [CommRing A] [IsDedekindDomain A] [Field E]
    [Algebra A E] [IsFractionRing A E]

def CountedClass (A : Type*) [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (σ : K →+* E) (F : List (List K × K)) (w r M : ℕ) : Prop :=
  (∀ m, seriesValue F (w * m + r) = 0) ∨
    ∃ (l n : ℕ) (c u : K) (f : Fin l → ℕ → K) (e : Fin l → ℕ) (owner : Fin n → Fin l),
      c ≠ 0 ∧ u ≠ 0 ∧ (∀ i, SimpleRepresentation (f i)) ∧ Function.Surjective owner ∧
      (∀ m, seriesValue F (w * m + r) = pisotValue c u w f e m) ∧
      ∀ m ≥ M, ∃ (B : BranchCounts A E n) (t : Fin l → E),
        BranchExpansion (fun i => σ (f i m)) t B.z owner ∧
        ∀ v ∈ B.V, (Counter.placeOrder v E).ord (σ c) = 0 ∧
          (Counter.placeOrder v E).ord (σ u) = 0 ∧ ∀ i, (Counter.placeOrder v E).ord (t i) = 0

theorem CountedClass.dichotomy {σ : K →+* E} {F : List (List K × K)} {w r M d : ℕ}
    (hc : CountedClass A σ F w r M) (hd : 0 < d) (hdw : d ∣ w) :
    (∃ b : ℕ → K, SimpleRepresentation b ∧ ∀ m, b m ^ d = seriesValue F (w * m + r)) ∨
      (∀ m, (∃ y : K, y ^ d = seriesValue F (w * m + r)) → m < M) := by
  rcases hc with hz | ⟨l,n,c,u,f,e,owner,hc,hu,hs,ho,he,hcount⟩
  · refine Or.inl ⟨fun _ => 0, ⟨0, fun m => (map_zero _).symm⟩, fun m => ?_⟩
    rw [zero_pow hd.ne',hz]
  have hb (m : ℕ) (hm : M ≤ m) : (∀ i, f i m ≠ 0) ∧ PisotIsolated c u f m := by
    obtain ⟨B,t,hB,ht⟩ := hcount m hm
    exact branch_isolation_pisot σ c u f m hB ho B.isolated ht
  rcases pisot_simple_dichotomy (a := seriesValue F) r hc hu hdw e he hs M
    (fun m hm => (hb m hm).1) (fun m hm => (hb m hm).2) with ⟨_,_,hs',he'⟩ | h
  · exact Or.inl ⟨_,hs',he'⟩
  · exact Or.inr h

variable [NumberField K]

def powerData_of_counts (v : SteppedPower) (a : K) (F : List (List K × K))
    (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a v.1)
    (hf : SeriesRepresents a v.2.2.2.2 F) (hd : 0 < v.2.1) (σ : K →+* E)
    (hc : ∀ r < autoStep v.1 v.2.1, CountedClass A σ F (autoStep v.1 v.2.1) r
      (cutoff (v.2.2.1.getD r 0) (v.2.2.2.1.getD r 0) + 1)) : PowerData v where
  K := K
  a := a
  F := F
  hgen := hgen
  ha := ha
  hr := hr
  hf := hf
  hd := hd
  classes := fun r h => (hc r h).dichotomy hd (autoStep_spec hgen hr hd).2.1

end
end Q474.Arithmetic.StackField
