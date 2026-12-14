import Mathlib

/-! Successive minima and the rational subspace in Q473, §§3.2–3.3.
The rational ambient space carries the norm induced from the real space.
The two rank comparisons are the only inputs about successive minima.
The coordinate index can be any finite type, in particular `Fin 4`. -/

namespace Q473.Polar

open Module

section ShortVectors

variable {V : Type*} [NormedAddCommGroup V] [Module ℚ V]

/-- The rational span of lattice vectors of length at most `r`. -/
def shortSpan (L : AddSubgroup V) (r : ℝ) : Submodule ℚ V :=
  Submodule.span ℚ {x : V | x ∈ L ∧ ‖x‖ ≤ r}

/-- Rank conditions at the i-th minimum and strictly below the next. -/
structure MinimaRanks (L : AddSubgroup V) (i : ℕ) (r t : ℝ) : Prop where
  attained : i ≤ finrank ℚ (shortSpan L r)
  below : finrank ℚ (Submodule.span ℚ {x : V | x ∈ L ∧ ‖x‖ < t}) ≤ i

variable [FiniteDimensional ℚ V] {L : AddSubgroup V} {i : ℕ} {r t : ℝ}

/-- The usual closed-ball characterization of the two successive minima
suffices. Enlarge the first radius separately for each test vector. -/
theorem MinimaRanks.of_closed_balls (hrt : r < t)
    (attained : i ≤ finrank ℚ (shortSpan L r))
    (minimal : ∀ s : ℝ, i + 1 ≤ finrank ℚ (shortSpan L s) → t ≤ s) :
    MinimaRanks L i r t := by
  have below : ∀ s : ℝ, s < t → finrank ℚ (shortSpan L s) ≤ i := by
    intro s hs
    exact le_of_not_gt fun h => hs.not_ge (minimal s h)
  refine ⟨attained, le_trans ?_ (below r hrt)⟩
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  intro x hx
  have heq : shortSpan L r = shortSpan L (max r ‖x‖) := by
    refine Submodule.eq_of_le_of_finrank_le ?_
      ((below _ (max_lt hrt hx.2)).trans attained)
    exact Submodule.span_mono fun _ hy => ⟨hy.1, hy.2.trans (le_max_left _ _)⟩
  rw [heq]
  exact Submodule.subset_span ⟨hx.1, le_max_right _ _⟩

theorem MinimaRanks.span_eq (h : MinimaRanks L i r t) (hrt : r < t) :
    shortSpan L r = Submodule.span ℚ {x : V | x ∈ L ∧ ‖x‖ < t} := by
  refine Submodule.eq_of_le_of_finrank_le ?_ (h.below.trans h.attained)
  exact Submodule.span_mono fun _ hx => ⟨hx.1, hx.2.trans_lt hrt⟩

theorem MinimaRanks.finrank_shortSpan (h : MinimaRanks L i r t) (hrt : r < t) :
    finrank ℚ (shortSpan L r) = i := by
  refine le_antisymm ?_ h.attained
  rw [h.span_eq hrt]
  exact h.below

theorem MinimaRanks.mem_of_lt (h : MinimaRanks L i r t) (hrt : r < t)
    {x : V} (hx : x ∈ L) (hxt : ‖x‖ < t) : x ∈ shortSpan L r := by
  rw [h.span_eq hrt]
  exact Submodule.subset_span ⟨hx, hxt⟩

/-- Take `u` to be the identity endomorphism and `B` to be the square of
the largest chosen prime. -/
theorem MinimaRanks.distinguished_mem (h : MinimaRanks L i r t)
    {u : V} (hu : u ∈ L) {B : ℝ} (hB : 1 ≤ B)
    (gap : B * max r ‖u‖ < t) : u ∈ shortSpan L r := by
  have ht : max r ‖u‖ < t :=
    (le_mul_of_one_le_left ((norm_nonneg u).trans (le_max_right _ _)) hB).trans_lt gap
  exact h.mem_of_lt ((le_max_left _ _).trans_lt ht) hu ((le_max_right _ _).trans_lt ht)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A sum-of-squares isometry is contractive on each individual block. -/
theorem norm_single_block_le (G : (ι → V) ≃ₗ[ℚ] (ι → V))
    (isom : ∀ x, ∑ j, ‖G x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2)
    (k j : ι) (v : V) : ‖G (Pi.single k v) j‖ ≤ ‖v‖ := by
  have hs : ‖G (Pi.single k v) j‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    calc
      _ ≤ ∑ a, ‖G (Pi.single k v) a‖ ^ 2 :=
        Finset.single_le_sum (f := fun a => ‖G (Pi.single k v) a‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ = ∑ a, ‖(Pi.single k v : ι → V) a‖ ^ 2 := isom _
      _ = ‖v‖ ^ 2 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro a _ hak
          simp [Pi.single_eq_of_ne hak]
        · simp
  exact le_of_sq_le_sq hs (norm_nonneg v)

/-- Clearing denominators places each output coordinate in the integral
lattice and strictly below the next minimum. -/
theorem MinimaRanks.cleared_single_mem (h : MinimaRanks L i r t)
    (G : (ι → V) ≃ₗ[ℚ] (ι → V))
    (isom : ∀ x, ∑ j, ‖G x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2)
    {D : ℕ} (clearDen : ∀ x : ι → V, (∀ a, x a ∈ L) → ∀ j, D • G x j ∈ L)
    {B U : ℝ} (hB : 1 ≤ B) (hD : (D : ℝ) ≤ B)
    (gap : B * max r U < t) (k j : ι) {v : V} (hv : v ∈ L) (hr : ‖v‖ ≤ r) :
    D • G (Pi.single k v) j ∈ shortSpan L r := by
  have hmax : 0 ≤ max r U := ((norm_nonneg v).trans hr).trans (le_max_left _ _)
  refine h.mem_of_lt (((le_max_left _ _).trans
    (le_mul_of_one_le_left hmax hB)).trans_lt gap) ?_ ?_
  · apply clearDen
    intro a
    by_cases ha : a = k
    · subst a
      simpa using hv
    · simp [Pi.single_eq_of_ne ha]
  · calc
      ‖D • G (Pi.single k v) j‖ ≤ (D : ℝ) * ‖G (Pi.single k v) j‖ := norm_nsmul_le
      _ ≤ B * max r U := mul_le_mul hD
        (((norm_single_block_le G isom k j v).trans hr).trans (le_max_left _ _))
        (norm_nonneg _) (zero_le_one.trans hB)
      _ < t := gap

/-- Checking the coordinate injections on a generating set suffices.
Finite dimensionality and invertibility upgrade inclusion to equality. -/
theorem map_span_power_eq (s : Set V) (G : (ι → V) ≃ₗ[ℚ] (ι → V))
    (gen : ∀ k v, v ∈ s → ∀ j, G (Pi.single k v) j ∈ Submodule.span ℚ s) :
    (Submodule.pi Set.univ (fun _ : ι => Submodule.span ℚ s)).map G.toLinearMap =
      Submodule.pi Set.univ (fun _ : ι => Submodule.span ℚ s) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [Submodule.map_le_iff_le_comap]
    intro x hx
    rw [← Finset.univ_sum_single x]
    apply Submodule.sum_mem
    intro k _
    have hk : Submodule.span ℚ s ≤
        ((Submodule.pi Set.univ (fun _ : ι => Submodule.span ℚ s)).comap
          G.toLinearMap).comap (LinearMap.single ℚ (fun _ : ι => V) k) := by
      apply Submodule.span_le.mpr
      intro v hv
      exact fun j _ => gen k v hv j
    exact hk (hx k (Set.mem_univ k))
  · exact (G.submoduleMap _).finrank_eq.le

/-- In the application `D = p*q`, `B = P^2` and `U = √(2m)`. -/
theorem MinimaRanks.map_shortSpan_power_eq (h : MinimaRanks L i r t)
    (G : (ι → V) ≃ₗ[ℚ] (ι → V))
    (isom : ∀ x, ∑ j, ‖G x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2)
    {D : ℕ} (hpos : 0 < D) (clearDen : ∀ x : ι → V, (∀ a, x a ∈ L) → ∀ j, D • G x j ∈ L)
    {B U : ℝ} (hB : 1 ≤ B) (hD : (D : ℝ) ≤ B) (gap : B * max r U < t) :
    (Submodule.pi Set.univ (fun _ : ι => shortSpan L r)).map G.toLinearMap =
      Submodule.pi Set.univ (fun _ : ι => shortSpan L r) := by
  refine map_span_power_eq {v : V | v ∈ L ∧ ‖v‖ ≤ r} G ?_
  intro k v hv j
  have hm := h.cleared_single_mem G isom clearDen hB hD gap k j hv.1 hv.2
  have hq : (D : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hm
  have hu := (shortSpan L r).smul_mem (D : ℚ)⁻¹ hm
  rw [inv_smul_smul₀ hq] at hu
  exact hu

end ShortVectors

/-- With one-based indexing, the last minimum is bounded by the identity
length times the gap factor raised to the power rank minus one. -/
theorem last_minimum_le_of_no_gap (μ : ℕ → ℝ) {rank : ℕ} (hrank : 0 < rank)
    {B U : ℝ} (hB : 1 ≤ B) (hU : 0 ≤ U) (first : μ 1 ≤ U)
    (noGap : ∀ i : ℕ, 1 ≤ i → i < rank → ¬ B * max (μ i) U < μ (i + 1)) :
    μ rank ≤ B ^ (rank - 1) * U := by
  have step : ∀ n : ℕ, n + 1 ≤ rank → μ (n + 1) ≤ B ^ n * U := by
    intro n
    induction n with
    | zero => intro _; simpa using first
    | succ n ih =>
      intro hn
      have hu : U ≤ B ^ n * U := le_mul_of_one_le_left hU (one_le_pow₀ hB)
      calc
        μ (n + 1 + 1) ≤ B * max (μ (n + 1)) U :=
          le_of_not_gt (noGap (n + 1) (by omega) (by omega))
        _ ≤ B * (B ^ n * U) :=
          mul_le_mul_of_nonneg_left (max_le (ih (by omega)) hu) (zero_le_one.trans hB)
        _ = B ^ (n + 1) * U := by rw [pow_succ', mul_assoc]
  simpa [Nat.sub_add_cancel hrank] using step (rank - 1) (by omega)

/-- A single bound for all ranks up to a common cap, e.g. `4 * m^2`. -/
theorem uniform_last_minimum_le (μ : ℕ → ℝ) {rank cap : ℕ}
    (hrank : 0 < rank) (hcap : rank ≤ cap)
    {P U : ℝ} (hP : 1 ≤ P) (hU : 0 ≤ U) (first : μ 1 ≤ U)
    (noGap : ∀ i : ℕ, 1 ≤ i → i < rank → ¬ P ^ 2 * max (μ i) U < μ (i + 1)) :
    μ rank ≤ (P ^ 2) ^ (cap - 1) * U := by
  refine (last_minimum_le_of_no_gap μ hrank (one_le_pow₀ hP) hU first noGap).trans ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_pow₀ hP) (Nat.sub_le_sub_right hcap 1)) hU

end Q473.Polar
