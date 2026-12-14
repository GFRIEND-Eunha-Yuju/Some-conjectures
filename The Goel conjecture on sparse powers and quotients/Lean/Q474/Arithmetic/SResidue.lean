import Q474.Arithmetic.SClearing
import Q474.Decision.QuotientTable

/-! One finite ring for all allowed denominator places. -/
namespace Q474.Arithmetic
open IsDedekindDomain NumberField Q474.Decision
variable {K ι : Type*} [Field K] [NumberField K]

omit [NumberField K] in
theorem integral_list_lift (cs : List K) (h : ∀ c ∈ cs, IsIntegral ℤ c) :
    ∃ Z : List (𝓞 K), Z.map (algebraMap (𝓞 K) K) = cs := by
  induction cs with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, hy⟩ := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact ⟨⟨x, h x List.mem_cons_self⟩ :: ys, congrArg (List.cons x) hy⟩

variable [Fintype ι]

theorem lift_series (z : 𝓞 K) (cs : ι → List K) (b : ι → K)
    (hb : ∀ i, b i ∈ (placeSupport z).integer K) :
    ∃ (D : ℕ) (Z : ι → List (𝓞 K)) (B : ι → 𝓞 K), 0 < D ∧
      (∀ i, (Z i).map (algebraMap (𝓞 K) K) = (cs i).map (fun c => (D : K) * c)) ∧
      ∀ i, (B i : K) = (z : K) ^ (D ^ Module.finrank ℚ K) * b i := by
  obtain ⟨D, hD, hdb, hdc⟩ := clear_series cs b
  have hZ (i : ι) : ∃ Z : List (𝓞 K),
      Z.map (algebraMap (𝓞 K) K) = (cs i).map (fun c => (D : K) * c) := by
    apply integral_list_lift
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hdc i c hc
  exact ⟨D, fun i => (hZ i).choose,
    fun i => ⟨_, (mem_integer_iff_mul_pow z hD (hdb i)).mp (hb i)⟩,
    hD, fun i => (hZ i).choose_spec, fun _ => rfl⟩

omit [NumberField K] in
theorem scale_integer_series (t : 𝓞 K) (Z : ι → List (𝓞 K)) (B : ι → 𝓞 K) (m : ℕ) :
    algebraMap (𝓞 K) K (expSum (fun i => (Z i).map (fun c => t * c)) B m) =
      algebraMap (𝓞 K) K t * algebraMap (𝓞 K) K (expSum Z B m) := by
  rw [← expSum_map, ← expSum_map, expSum, expSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map]
  simp only [Function.comp_def, map_mul]
  have he := horner_scale (algebraMap (𝓞 K) K t) (m : K)
    ((Z i).map (algebraMap (𝓞 K) K))
  rw [List.map_map] at he
  simp only [Function.comp_def] at he
  rw [he, mul_assoc]

theorem residue_detects_original_S [DecidableEq ι]
    (z : 𝓞 K) (cs : ι → List K) (b : ι → K)
    (D : ℕ) (hD : 0 < D)
    [Fintype (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)})] [DecidableEq (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)})]
    (Z : ι → List (𝓞 K)) (B : ι → 𝓞 K)
    (hZ : ∀ i, (Z i).map (algebraMap (𝓞 K) K) = (cs i).map (fun c => (D : K) * c))
    (hB : ∀ i, (B i : K) = (z : K) ^ (D ^ Module.finrank ℚ K) * b i)
    (m : ℕ) :
    let t := z ^ (D ^ Module.finrank ℚ K)
    let φ := Ideal.Quotient.mk (Ideal.span {(D : 𝓞 K)})
    (residueTable (fun i => ((Z i).map (fun c => t * c)).map φ) (fun i => φ (B i))).accept m =
      true ↔ expSum cs b m ∈ (placeSupport z).integer K := by
  let t := z ^ (D ^ Module.finrank ℚ K)
  have ht : (t : K) = (z : K) ^ (D ^ Module.finrank ℚ K) :=
    map_pow (algebraMap (𝓞 K) K) z _
  have hD' : (D : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hi : Function.Injective (algebraMap (𝓞 K) K) := Subtype.val_injective
  refine (residueTable_integral (algebraMap (𝓞 K) K) hi (D : 𝓞 K) hD'
    (fun i => (Z i).map (fun c => t * c)) B m).trans ?_
  have he := scaled_expSum _ D cs b Z B hZ hB m
  let x := ((z : K) ^ (D ^ Module.finrank ℚ K)) ^ m * expSum cs b m
  have hx : IsIntegral ℤ ((D : K) * x) := by
    rw [← show algebraMap (𝓞 K) K (expSum Z B m) = (D : K) * x from he]
    exact (expSum Z B m).isIntegral_coe
  have hs : x ∈ (placeSupport z).integer K ↔ expSum cs b m ∈ (placeSupport z).integer K := by
    unfold x
    rw [← pow_mul]
    exact mul_support_pow_iff _ _ _
  rw [← hs, mem_integer_iff_mul_pow z hD hx, map_natCast]
  have heq : algebraMap (𝓞 K) K (expSum (fun i => (Z i).map (fun c => t * c)) B m) / (D : K) =
      (z : K) ^ (D ^ Module.finrank ℚ K) * x := by
    apply (div_eq_iff (Nat.cast_ne_zero.mpr hD.ne' : (D : K) ≠ 0)).mpr
    rw [scale_integer_series, show algebraMap (𝓞 K) K t = _ from ht,
      show algebraMap (𝓞 K) K (expSum Z B m) = (D : K) * x from he]
    rw [mul_comm (D : K) x]
    exact (mul_assoc _ x (D : K)).symm
  rw [heq]
  exact ⟨fun ⟨a, ha⟩ => ha ▸ a.isIntegral_coe, fun h => ⟨⟨_, h⟩, rfl⟩⟩

theorem exists_original_S_table (S : Set (HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    (cs : ι → List K) (b : ι → K) (hb : ∀ i, b i ∈ S.integer K) :
    ∃ T : PeriodicTable, 0 < T.period ∧
      ∀ m, T.accept m = true ↔ expSum cs b m ∈ S.integer K := by
  classical
  obtain ⟨z, _, rfl⟩ := exists_placeSupport S hS
  obtain ⟨D, Z, B, hD, hZ, hB⟩ := lift_series z cs b hb
  have hne : Ideal.span {(D : 𝓞 K)} ≠ ⊥ :=
    Submodule.span_singleton_eq_bot.mp.mt (Nat.cast_ne_zero.mpr hD.ne')
  let : Finite (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)}) :=
    Ring.HasFiniteQuotients.finiteQuotient hne
  let := Fintype.ofFinite (𝓞 K ⧸ Ideal.span {(D : 𝓞 K)})
  let t := z ^ (D ^ Module.finrank ℚ K)
  let φ := Ideal.Quotient.mk (Ideal.span {(D : 𝓞 K)})
  exact ⟨residueTable (fun i => ((Z i).map (fun c => t * c)).map φ) (fun i => φ (B i)),
    residueTable_pos _ _, residue_detects_original_S z cs b D hD Z B hZ hB⟩

end Q474.Arithmetic
