import Mathlib

namespace Q476.Growth

/-- Each bad position has an offset and a component witnessing a hit.
    In a sufficiently late window, no two positions share such a pair. -/
theorem sparse_windows {d : ℕ} {hit : Fin d → ℕ → Prop} {bad : ℕ → Prop}
    [DecidablePred bad] {w : ℕ}
    (cover : ∀ i : ℕ, bad i → ∃ a : ℕ, a < w ∧ ∃ c : Fin d, hit c (i+a))
    (late : ∀ q : ℕ, ∃ N : ℕ, ∀ c : Fin d, ∀ i j : ℕ,
      N ≤ i → i < j → j ≤ i+q → hit c i → ¬ hit c j) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((Finset.range m).filter (fun j => bad (n+j))).card ≤ w*d := by
  intro m
  obtain ⟨N, separated⟩ := late m
  refine ⟨N, ?_⟩
  intro n hn
  let positions := (Finset.range m).filter (fun j => bad (n+j))
  have witnesses : ∀ j : positions, ∃ p : Fin w × Fin d,
      hit p.2 (n + j.val + p.1.val) := by
    intro j
    obtain ⟨a, ha, c, hc⟩ := cover (n + j.val) (Finset.mem_filter.mp j.property).2
    exact ⟨(⟨a, ha⟩, c), hc⟩
  choose witnessPair realizes using witnesses
  have collision (j k : positions) (hjk : j.val < k.val)
      (same : witnessPair j = witnessPair k) : False := by
    have hk : k.val < m := Finset.mem_range.mp (Finset.mem_filter.mp k.property).1
    have second := realizes k
    rw [← same] at second
    exact separated (witnessPair j).2 (n + j.val + (witnessPair j).1.val)
      (n + k.val + (witnessPair j).1.val) (by omega) (by omega) (by omega)
      (realizes j) second
  have inj : Function.Injective witnessPair := by
    intro j k same
    apply Subtype.ext
    exact le_antisymm (le_of_not_gt (fun h => collision k j h same.symm))
      (le_of_not_gt (fun h => collision j k h same))
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective witnessPair inj

end Q476.Growth
