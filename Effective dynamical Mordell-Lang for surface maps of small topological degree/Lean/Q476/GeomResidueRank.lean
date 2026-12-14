import Mathlib

/-!
# Q476. Residue degree below the generic degree

Divide a nontrivial relation by a coefficient of largest valuation
in the multiplicative convention. Every resulting coefficient belongs
to the valuation ring, and the chosen coefficient reduces to one.
-/

namespace Q476.GeomResidueRank

open IsLocalRing

section Normalize

variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A finite family of coefficients can be scaled into the valuation ring
with a specified unit coefficient at a maximizing index. -/
theorem normalize {ι : Type*} (s : Finset ι) (g : ι → K)
    {i : ι} (hi : i ∈ s) (hne : g i ≠ 0) :
    ∃ j ∈ s, ∃ r : ι → R, r j = 1 ∧
      ∀ t ∈ s, algebraMap R K (r t) = g t / g j := by
  classical
  obtain ⟨j, hj, hmax⟩ :=
    s.exists_max_image (fun t => ValuationRing.valuation R K (g t)) ⟨i, hi⟩
  have hpos : 0 < ValuationRing.valuation R K (g j) :=
    ((ValuationRing.valuation R K).pos_iff.mpr hne).trans_le (hmax i hi)
  have hjne := (ValuationRing.valuation R K).pos_iff.mp hpos
  have integral (t : ι) : ∃ a : R, t ∈ s → algebraMap R K a = g t / g j := by
    by_cases ht : t ∈ s
    · have h : g t / g j ∈ (ValuationRing.valuation R K).integer := by
        change ValuationRing.valuation R K (g t / g j) ≤ 1
        rw [Valuation.map_div, div_le_one₀ hpos]
        exact hmax t ht
      obtain ⟨a, ha⟩ := (ValuationRing.mem_integer_iff R K _).mp h
      exact ⟨a, fun _ => ha⟩
    · exact ⟨0, fun h => (ht h).elim⟩
  choose r hr using integral
  refine ⟨j, hj, r, ?_, hr⟩
  apply IsFractionRing.injective R K
  rw [hr j hj, map_one, div_self hjne]

end Normalize

section Lift

variable (R : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    {S : Type*} [CommRing S] [IsDomain S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (K E : Type*) [Field K] [Field E]
    [Algebra R K] [IsFractionRing R K] [Algebra S E] [IsFractionRing S E]
    [Algebra K E] [Algebra R E] [IsScalarTower R K E] [IsScalarTower R S E]

/-- Independence in the residue field implies independence of any lifts
in the extension of fraction fields. -/
theorem lift_independent {ι : Type*} (x : ι → S)
    (h : LinearIndependent (ResidueField R) (fun i => residue S (x i))) :
    LinearIndependent K (fun i => algebraMap S E (x i)) := by
  classical
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  change (∑ t ∈ s, g t • algebraMap S E (x t)) = 0 at hg
  by_contra hne
  obtain ⟨j, hj, r, hrj, hr⟩ := normalize R s g hi hne
  have hs : (∑ t ∈ s, algebraMap R S (r t) * x t) = 0 := by
    apply IsFractionRing.injective S E
    rw [map_sum, map_zero]
    calc
      _ = ∑ t ∈ s, (g j)⁻¹ • (g t • algebraMap S E (x t)) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [map_mul, ← IsScalarTower.algebraMap_apply R S E,
          IsScalarTower.algebraMap_apply R K E, hr t ht, div_eq_inv_mul,
          smul_smul, Algebra.smul_def]
      _ = 0 := by rw [← Finset.smul_sum, hg, smul_zero]
  have hres : (∑ t ∈ s, residue R (r t) • residue S (x t)) = 0 := by
    simpa only [map_sum, map_mul, map_zero, Algebra.smul_def,
      ResidueField.algebraMap_residue] using congrArg (residue S) hs
  have hjzero := h s (fun t => residue R (r t)) hres j hj
  change residue R (r j) = 0 at hjzero
  rw [hrj, map_one] at hjzero
  exact one_ne_zero hjzero

end Lift

section Degree

variable (R S K E : Type*) [CommRing R] [IsDomain R] [ValuationRing R]
    [CommRing S] [IsDomain S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    [Field K] [Field E] [Algebra R K] [IsFractionRing R K]
    [Algebra S E] [IsFractionRing S E] [Algebra K E] [Algebra R E]
    [IsScalarTower R K E] [IsScalarTower R S E] [FiniteDimensional K E]

/-- The residue extension is finite, and its degree is bounded by the
degree of the extension of fraction fields. -/
theorem finite_and_finrank_le :
    FiniteDimensional (ResidueField R) (ResidueField S) ∧
    Module.finrank (ResidueField R) (ResidueField S) ≤ Module.finrank K E := by
  classical
  let b := Module.Free.chooseBasis (ResidueField R) (ResidueField S)
  choose x hx using fun i => residue_surjective (R := S) (b i)
  have hlin := lift_independent R K E x (by
    rw [show (fun i => residue S (x i)) = ⇑b from funext hx]
    exact b.linearIndependent)
  letI : Finite (Module.Free.ChooseBasisIndex (ResidueField R) (ResidueField S)) :=
    hlin.finite
  letI := Fintype.ofFinite (Module.Free.ChooseBasisIndex (ResidueField R) (ResidueField S))
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b]
  exact hlin.fintype_card_le_finrank

theorem finrank_le :
    Module.finrank (ResidueField R) (ResidueField S) ≤ Module.finrank K E :=
  (finite_and_finrank_le R S K E).2

end Degree

end Q476.GeomResidueRank
