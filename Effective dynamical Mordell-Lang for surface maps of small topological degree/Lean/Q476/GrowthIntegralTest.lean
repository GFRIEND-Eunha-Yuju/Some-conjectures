import Q476.GrowthBasisTest
import Q476.GrowthTrace
import Q476.GrowthBasisLift
import Q476.GrowthRationalBasis
import Q476.GrowthResidueBasis

/-! A finite integral-basis test. The recovery matrix certifies spanning
    over the rationals. The trace certificate bounds all denominators. -/

namespace Q476.Growth.RationalTable

open NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] (t : RationalTable K)

def ValidBasis (v : Fin t.rank → K) (M : Matrix (Fin t.rank) (Fin t.rank) ℚ)
    (D : ℕ) (L : Matrix (Fin t.rank) (Fin t.rank) ℤ) : Prop :=
  0 < D ∧
  (∀ j, ∑ i, M j i • v i = t.table j) ∧
  (∀ i, t.integral (v i) = true) ∧
  (∀ i j, (∑ k, (L i k : ℚ) * t.trace (v k * v j)) = if i = j then (D : ℚ) else 0) ∧
  ∀ c : Fin t.rank → Fin D,
    t.integral (∑ i, (((c i).val : ℚ) / D) • v i) = true → ∀ i, (c i).val = 0

instance decidableValidBasis (v : Fin t.rank → K) (M : Matrix (Fin t.rank) (Fin t.rank) ℚ)
    (D : ℕ) (L : Matrix (Fin t.rank) (Fin t.rank) ℤ) :
    Decidable (t.ValidBasis v M D L) := by
  unfold ValidBasis
  infer_instance

theorem basis_test_sound {v : Fin t.rank → K} {M : Matrix (Fin t.rank) (Fin t.rank) ℚ}
    {D : ℕ} {L : Matrix (Fin t.rank) (Fin t.rank) ℤ} (h : t.ValidBasis v M D L) :
    ∃ z : Module.Basis (Fin t.rank) ℤ (𝓞 K), ∀ i, (z i : K) = v i := by
  obtain ⟨hD, recover, integral, traceCert, test⟩ := h
  obtain ⟨b, hb⟩ := basis_of_recovery t.table t.valid v M recover
  have eq : v = (fun i => b i) := funext hb
  subst v
  have hint : ∀ i, IsIntegral ℤ (b i) := fun i => (t.integral_iff _).mp (integral i)
  simp only [trace_eq] at traceCert
  apply lift_integral_basis b hint
  intro x
  exact integral_coordinates_of_residue_sum b hint D hD (trace_denominator b hint D L traceCert)
    (fun c hc => test c ((t.integral_iff _).mpr hc)) (x : K) x.isIntegral_coe

theorem basis_test_complete :
    ∃ v M D L, t.ValidBasis v M D L := by
  let z : Module.Basis (Fin t.rank) ℤ (𝓞 K) :=
    Module.finBasisOfFinrankEq ℤ (𝓞 K) ((RingOfIntegers.rank K).trans t.rank_eq.symm)
  obtain ⟨b, _, hint, coord⟩ := extend_integral_basis z
  obtain ⟨D, hD, L, hL⟩ := exists_trace_denominator b
  refine ⟨fun i => b i, Matrix.of (fun j i => b.repr (t.table j) i), D, L,
    hD, fun j => b.sum_repr (t.table j), fun i => (t.integral_iff _).mpr (hint i), ?_, ?_⟩
  · simpa only [trace_eq] using hL
  intro c hc i
  let x : 𝓞 K := ⟨∑ j, (((c j).val : ℚ) / D) • b j, (t.integral_iff _).mp hc⟩
  obtain ⟨a, ha⟩ := coord x i
  change b.repr (∑ j, (((c j).val : ℚ) / D) • b j) i = (a : ℚ) at ha
  rw [b.repr_sum_self] at ha
  have nonneg : 0 ≤ a := by
    have h : (0 : ℚ) ≤ a := ha ▸ (by positivity : (0 : ℚ) ≤ (c i).val / (D : ℚ))
    exact_mod_cast h
  have small : a < 1 := by
    have h : (a : ℚ) < 1 := by
      rw [← ha, div_lt_one (by exact_mod_cast hD : (0 : ℚ) < D)]
      exact_mod_cast (c i).isLt
    exact_mod_cast h
  have ha0 : a = 0 := by omega
  rw [ha0, Int.cast_zero, div_eq_zero_iff] at ha
  exact_mod_cast ha.resolve_right (by exact_mod_cast hD.ne')

end Q476.Growth.RationalTable
