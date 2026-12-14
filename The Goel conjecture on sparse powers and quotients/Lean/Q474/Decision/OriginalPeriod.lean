import Q474.Decision.UniformPeriod
import Q474.Arithmetic.SResidue

namespace Q474.Decision

open NumberField IsDedekindDomain Q474.Arithmetic

variable {K ι : Type*} [Field K] [NumberField K] [Fintype ι]

theorem original_period (z : 𝓞 K) (cs : ι → List K) (b : ι → K)
    (hb : ∀ i, b i ∈ (placeSupport z).integer K)
    (D : ℕ) (hD : 0 < D)
    (hdb : ∀ i, IsIntegral ℤ ((D : K) * b i))
    (hdc : ∀ i, ∀ c ∈ cs i, IsIntegral ℤ ((D : K) * c))
    (m : ℕ) (hm : stateBound D (Module.finrank ℚ K) (Fintype.card ι) ≤ m) :
    expSum cs b (m + (stateBound D (Module.finrank ℚ K) (Fintype.card ι)).factorial)
      ∈ (placeSupport z).integer K ↔ expSum cs b m ∈ (placeSupport z).integer K := by
  classical
  have hZ (i : ι) : ∃ Z : List (𝓞 K),
      Z.map (algebraMap (𝓞 K) K) = (cs i).map (fun c => (D : K) * c) := by
    apply integral_list_lift
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hdc i c hc
  choose Z hZ' using hZ
  let B : ι → 𝓞 K := fun i => ⟨_, (mem_integer_iff_mul_pow z hD (hdb i)).mp (hb i)⟩
  have hB (i : ι) : (B i : K) = (z : K) ^ (D ^ Module.finrank ℚ K) * b i := rfl
  have hne : Ideal.span {(D : 𝓞 K)} ≠ ⊥ :=
    Submodule.span_singleton_eq_bot.mp.mt (Nat.cast_ne_zero.mpr hD.ne')
  letI : Finite (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)}) :=
    Ring.HasFiniteQuotients.finiteQuotient hne
  letI := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)})
  have hcard : Fintype.card (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)}) = D ^ Module.finrank ℚ K := by
    rw [← Nat.card_eq_fintype_card]
    change Ideal.absNorm (Ideal.span {(D : 𝓞 K)}) = _
    rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]
  have h := residue_detects_original_S z cs b D hD Z B hZ' hB
  dsimp only at h
  rw [← h, ← h m, residueTable_factorial _ _ hcard hm]

end Q474.Decision
