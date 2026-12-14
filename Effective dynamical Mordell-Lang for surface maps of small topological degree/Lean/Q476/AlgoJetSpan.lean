import Q476.AlgoJet
import Q476.AlgoJetShift

/-! Truncating the multipliers after translation is lossless, including
at N = 0. The enumeration need only cover all required exponents. -/

namespace Q476.Algo.LocalCharts

open MvPolynomial

variable {L : Type*} [Field L] {d l : ℕ}

private theorem jetIndex_full (N : ℕ) (a : Fin d →₀ ℕ) (ha : a.degree < N) :
    ∃ t : Fin (jetIndices d N).length,
      Finsupp.equivFunOnFinite.symm ((jetIndices d N).get t) = a := by
  have h : Finsupp.equivFunOnFinite a ∈ jetIndices d N := by
    rw [mem_jetIndices]
    rw [Finsupp.degree_eq_sum] at ha
    exact ha
  obtain ⟨t, ht⟩ := List.mem_iff_get.mp h
  exact ⟨t, by rw [ht, Equiv.symm_apply_apply]⟩

private theorem truncated_product (N : ℕ) (p q : MvPolynomial (Fin d) L) :
    ∃ u : Fin (jetIndices d N).length → L, ∀ a : Fin d →₀ ℕ, a.degree < N →
      (p * q).coeff a = ∑ t, (monomial
        (Finsupp.equivFunOnFinite.symm ((jetIndices d N).get t)) (u t) * q).coeff a := by
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr =>
      obtain ⟨u, hu⟩ := hp
      obtain ⟨v, hv⟩ := hr
      refine ⟨fun t => u t + v t, fun a ha => ?_⟩
      simp only [add_mul, MvPolynomial.coeff_add, map_add, Finset.sum_add_distrib,
        hu a ha, hv a ha]
  | monomial b c =>
      by_cases hb : b.degree < N
      · obtain ⟨t, ht⟩ := jetIndex_full N b hb
        refine ⟨fun k => if k = t then c else 0, fun a _ => ?_⟩
        rw [Finset.sum_eq_single t]
        · rw [ht]
          simp
        · intro k _ hkt
          simp [hkt]
        · simp
      · refine ⟨fun _ => 0, fun a ha => ?_⟩
        have hn : ¬ b ≤ a := by
          intro h
          apply hb
          apply lt_of_le_of_lt _ ha
          rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
          exact Finset.sum_le_sum (fun i _ => h i)
        simp [coeff_monomial_mul', hn]

theorem mem_jet_span_iff (x : Fin d → L) (N : ℕ) (p : MvPolynomial (Fin d) L)
    (G : Fin l → MvPolynomial (Fin d) L) :
    p ∈ Ideal.span (Set.range G) ⊔ (RingHom.ker (MvPolynomial.eval x)) ^ N ↔
    ∃ u : Fin l → Fin (jetIndices d N).length → L, ∀ a ∈ jetIndices d N,
      (shift x p).coeff (Finsupp.equivFunOnFinite.symm a) =
        ∑ k, ∑ t, (monomial (Finsupp.equivFunOnFinite.symm ((jetIndices d N).get t))
          (u k t) * shift x (G k)).coeff (Finsupp.equivFunOnFinite.symm a) := by
  constructor
  · intro h
    obtain ⟨r, hr, s, hs, hrs⟩ := Submodule.mem_sup.mp h
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
    choose u hu using fun k => truncated_product N (shift x (c k)) (shift x (G k))
    refine ⟨u, fun a ha => ?_⟩
    have hdeg : (Finsupp.equivFunOnFinite.symm a).degree < N := by
      rw [Finsupp.degree_eq_sum]
      exact (mem_jetIndices N a).mp ha
    have hz := (mem_pow_iff x N s).mp hs _ hdeg
    rw [← hrs, map_add, MvPolynomial.coeff_add, hz, add_zero, ← hc, map_sum,
      MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul]
    exact hu k _ hdeg
  · rintro ⟨u, hu⟩
    choose c hc using fun k => shift_surjective x
      (∑ t, monomial (Finsupp.equivFunOnFinite.symm ((jetIndices d N).get t)) (u k t))
    refine Submodule.mem_sup.mpr ⟨∑ k, c k * G k,
      Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩,
      p - ∑ k, c k * G k, ?_, by abel⟩
    apply (mem_pow_iff x N _).mpr
    intro a ha
    obtain ⟨t, ht⟩ := jetIndex_full N a ha
    rw [map_sub, MvPolynomial.coeff_sub, sub_eq_zero, map_sum, MvPolynomial.coeff_sum,
      ← ht, hu _ (List.get_mem _ t)]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [map_mul, hc, Finset.sum_mul, MvPolynomial.coeff_sum]

end Q476.Algo.LocalCharts
