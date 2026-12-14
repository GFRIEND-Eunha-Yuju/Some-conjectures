import Q474.Decision.Subring
import Q474.Decision.Combine

namespace Q474.Decision

variable {K ι ν : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    (O : ν → Subring K) (d : ∀ v, O v)
    [∀ v, Fintype (O v ⧸ Ideal.span {d v})]
    [∀ v, DecidableEq (O v ⧸ Ideal.span {d v})]
    (coeff : ∀ v, ι → List (O v)) (base : ∀ v, ι → O v)

/-- Only finitely many places are sampled, always outside the original S. -/
def simpleTable (places : List ν) (bound : ℕ) (nonzero : ℕ → Bool) : PeriodicTable :=
  (PeriodicTable.allPlaces
    (places.map (fun v => subringTable (O v) (d v) (coeff v) (base v)))).removeZeros
      bound nonzero

theorem simpleTable_pos (places : List ν) (bound : ℕ) (nonzero : ℕ → Bool) :
    0 < (simpleTable O d coeff base places bound nonzero).period := by
  unfold simpleTable PeriodicTable.removeZeros tabulate
  apply PeriodicTable.allPlaces_pos
  intro a ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
  exact subringTable_pos _ _ _ _

theorem simpleTable_exact (places : List ν) (bound : ℕ) (nonzero : ℕ → Bool)
    (S : Set ν) (F G H : ℕ → K) (identity : ∀ n, F n = G n * H n)
    (htest : ∀ n, nonzero n = true ↔ G n ≠ 0)
    (hG : ∀ n, bound < n → G n ≠ 0)
    (hout : ∀ v ∈ places, v ∉ S)
    (hd : ∀ v ∈ places, d v ≠ 0)
    (hcleared : ∀ v ∈ places, ∀ n, H n =
      (O v).subtype (expSum (coeff v) (base v) n) / (O v).subtype (d v))
    (hrest : ∀ v, v ∉ S → v ∉ places →
      ∃ (c : ι → List (O v)) (b : ι → O v), ∀ n,
        H n = expSum (fun i => (c i).map (O v).subtype) (fun i => (O v).subtype (b i)) n)
    (n : ℕ) :
    (simpleTable O d coeff base places bound nonzero).accept n = true ↔
      G n ≠ 0 ∧ ∀ v, v ∉ S → F n / G n ∈ O v := by
  let tables := places.map (fun v => subringTable (O v) (d v) (coeff v) (base v))
  have hp : ∀ a ∈ tables, 0 < a.period := by
    intro a ha
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha
    exact subringTable_pos _ _ _ _
  have ht : ∀ i, bound < i → nonzero i = true := fun i hi => (htest i).mpr (hG i hi)
  have he (hg : G n ≠ 0) : F n / G n = H n := by
    rw [identity n, mul_comm, mul_div_cancel_right₀ _ hg]
  unfold simpleTable
  rw [PeriodicTable.removeZeros_accept _ (PeriodicTable.allPlaces_pos _ hp) ht,
    Bool.and_eq_true, PeriodicTable.allPlaces_accept _ hp, htest]
  constructor
  · rintro ⟨h, hg⟩
    refine ⟨hg, fun v hv => ?_⟩
    rw [he hg]
    by_cases hvp : v ∈ places
    · rw [hcleared v hvp n]
      exact (subringTable_iff (O v) (d v) (hd v hvp) (coeff v) (base v) n).mp
        (h _ (List.mem_map.mpr ⟨v, hvp, rfl⟩))
    · obtain ⟨c, b, hb⟩ := hrest v hv hvp
      rw [hb]
      exact expSum_mem (O v) c b n
  · rintro ⟨hg, h⟩
    refine ⟨?_, hg⟩
    intro a ha
    obtain ⟨v, hvp, rfl⟩ := List.mem_map.mp ha
    apply (subringTable_iff (O v) (d v) (hd v hvp) (coeff v) (base v) n).mpr
    rw [← hcleared v hvp n, ← he hg]
    exact h v (hout v hvp)

end Q474.Decision
