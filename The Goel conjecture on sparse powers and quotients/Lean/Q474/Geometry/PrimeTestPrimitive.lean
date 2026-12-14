import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Localization.Integral
import Mathlib.Tactic.FieldSimp

namespace Q474.Geometry
open IntermediateField Polynomial
noncomputable section

variable {E ι : Type} [Field E]

private theorem rational_in_integral_generator (R F : Type)
    [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [Algebra F E] [Algebra R E] [IsScalarTower R F E] {z x : E}
    (hx : x ∈ IntermediateField.adjoin F ({z} : Set E)) :
    ∃ a b : R[X], aeval z b ≠ 0 ∧ aeval z a = x * aeval z b := by
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = z := Set.mem_singleton_iff.mp hy
    exact ⟨X, 1, by simp, by simp⟩
  | algebraMap c =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective R c
    have hn : algebraMap R E b ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply R F E]
      exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)
    refine ⟨C a, C b, by simpa using hn, ?_⟩
    rw [aeval_C, aeval_C, map_div₀, ← IsScalarTower.algebraMap_apply R F E,
      ← IsScalarTower.algebraMap_apply R F E, div_mul_cancel₀ _ hn]
  | add x y _ _ hx hy =>
    obtain ⟨a, b, hb, ha⟩ := hx
    obtain ⟨c, d, hd, hc⟩ := hy
    refine ⟨a * d + c * b, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_add, map_mul, map_mul, map_mul, ha, hc]
    ring
  | inv x _ hx =>
    obtain ⟨a, b, hb, ha⟩ := hx
    by_cases h : x = 0
    · exact ⟨0, 1, by simp, by simp [h]⟩
    exact ⟨b, a, by rw [ha]; exact mul_ne_zero h hb, by rw [ha, inv_mul_cancel_left₀ h]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, b, hb, ha⟩ := hx
    obtain ⟨c, d, hd, hc⟩ := hy
    refine ⟨a * c, b * d, by rw [map_mul]; exact mul_ne_zero hb hd, ?_⟩
    rw [map_mul, map_mul, ha, hc]
    ring

theorem prime_test_primitive (R F : Type)
    [CommRing R] [IsDomain R] [Field F] [CharZero F]
    [Algebra R F] [IsFractionRing R F] [Algebra F E] [Algebra R E] [IsScalarTower R F E]
    [Fintype ι] (x : ι → E) (hx : ∀ i, IsIntegral R (x i)) :
    ∃ z : E, IsIntegral R z ∧ ∃ (q : R[X]) (a : ι → R[X]),
      aeval z q ≠ 0 ∧ ∀ i, aeval z (a i) = x i * aeval z q := by
  classical
  let L := IntermediateField.adjoin F (Set.range x)
  haveI : FiniteDimensional F L := by
    apply IntermediateField.finiteDimensional_adjoin
    rintro _ ⟨i, rfl⟩
    exact ((IsFractionRing.isAlgebraic_iff R F E).mp (hx i).isAlgebraic).isIntegral
  obtain ⟨u, hu⟩ := Field.exists_primitive_element F L
  have hu' : IsIntegral F (L.val u) :=
    (Algebra.IsIntegral.isIntegral (R := F) u).map L.val
  obtain ⟨r, hr, hi⟩ :=
    ((IsFractionRing.isAlgebraic_iff R F E).mpr hu'.isAlgebraic).exists_integral_multiple
  let z := r • L.val u
  let T := IntermediateField.adjoin F ({z} : Set E)
  have hz : z ∈ T := IntermediateField.subset_adjoin _ _ (Set.mem_singleton z)
  have hmem : L.val u ∈ T := by
    have hn := (map_ne_zero_iff (algebraMap R F) (IsFractionRing.injective R F)).mpr hr
    have hn' := (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hn
    change r • L.val u ∈ T at hz
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R F E] at hz
    simpa only [inv_mul_cancel_left₀ hn'] using
      T.mul_mem (T.inv_mem (T.algebraMap_mem (algebraMap R F r))) hz
  have hle : (⊤ : IntermediateField F L) ≤ T.comap L.val := by
    rw [← hu, IntermediateField.adjoin_simple_le_iff]
    exact hmem
  have hcoord (i : ι) : x i ∈ T := by
    let y : L := ⟨x i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
    exact hle (show y ∈ (⊤ : IntermediateField F L) from IntermediateField.mem_top)
  choose a b hb ha using fun i => rational_in_integral_generator R F (z := z) (hcoord i)
  refine ⟨z, hi, ∏ i, b i, fun i => a i * ∏ j ∈ Finset.univ.erase i, b j, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hb i
  · intro i
    rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ i), map_mul, map_mul,
      ha, mul_assoc]

end
end Q474.Geometry

