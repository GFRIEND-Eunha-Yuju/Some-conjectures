import Mathlib
import Q476.GrowthArithmetic
import Q476.GrowthEscape
import Q476.GrowthFinite
import Q476.GrowthSparsity
import Q476.GrowthDecay
import Q476.GrowthWindow

/-! Sections 5–6 for one residue subsequence. -/

namespace Q476.Growth

private theorem step_of_recurrence {h : ℕ → ℝ} {E : ℕ → Prop} {b T M : ℝ}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T)
    (recurrence : ∀ i : ℕ, ¬ E i → (4*b+2)*h (i+1) - M ≤ h (i+2)+b*h i) :
    ∀ i : ℕ, ¬ E i → T < h (i+1) → h i ≤ 2*h (i+1) → 2*b*h (i+1) < h (i+2) := by
  intro i outside high previous
  exact growth_step hb (hM.trans_lt high) (hT.trans_lt high) previous (recurrence i outside)

/-- Section 5. The certificate at s excludes all exceptional visits from s on. -/
theorem window_sound {h : ℕ → ℝ} {E : ℕ → Prop} {b T M B C : ℝ} {L s : ℕ}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T) (hC : C ≤ T)
    (hL : 0 < L) (hgap : B+1 ≤ (2*b)^L)
    (recurrence : ∀ i : ℕ, ¬ E i → (4*b+2)*h (i+1) - M ≤ h (i+2)+b*h i)
    (endpoint : ∀ i : ℕ, E (i+L) → h (i+L) ≤ B*h i+C)
    (cert : Window h E b T L s) : ∀ n : ℕ, s ≤ n → ¬ E n := by
  refine escape_window hb hT hL (step_of_recurrence hb hT hM recurrence) ?_ cert.1 cert.2
  intro i high grow visit
  exact (growth_endpoint (h := h) (s := i) hb hgap (hC.trans_lt high)
    (hT.trans_lt high) grow).not_ge (endpoint i visit)

/-- Section 6. The finite family may include singletons as well as curves. -/
theorem window_exists {h : ℕ → ℝ} {E : ℕ → Prop} {b T M K : ℝ} {L d N₀ : ℕ}
    {hit : Fin d → ℕ → Prop}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T)
    (recurrence : ∀ i : ℕ, ¬ E i → (4*b+2)*h (i+1) - M ≤ h (i+2)+b*h i)
    (cover : ∀ i : ℕ, E i → ∃ c : Fin d, hit c i)
    (returns : ∀ c : Fin d, ∀ j : ℕ, 0 < j → {i : ℕ | hit c i ∧ hit c (i+j)}.Finite)
    (high : ∀ t : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t < h n)
    (hK : 1 ≤ K) (bound : ∀ i : ℕ, N₀ ≤ i → h (i+1) ≤ K*h i) :
    ∃ s : ℕ, Window h E b T L s := by
  classical
  by_contra absent
  obtain ⟨N, tail⟩ := high T
  let bad : ℕ → Prop := fun i => ∃ a : ℕ, a < L+2 ∧ E (i+a)
  refine decay_contradiction (bad := bad) (R := (L+2)*d) (N₀ := max N N₀)
    hK high (fun i hi => bound i ((le_max_right N N₀).trans hi)) ?_ ?_
  · intro i hi clear
    by_contra! start
    apply absent
    refine ⟨i+1, window_trigger hb hT (step_of_recurrence hb hT hM recurrence) ?_ start.le⟩
    intro a ha
    exact ⟨fun visit => clear ⟨a, ha, visit⟩, tail (i+a) (by omega)⟩
  · refine sparse_windows (bad := bad) (w := L+2) (hit := hit) ?_ (returns_tail returns)
    rintro i ⟨a, ha, visit⟩
    exact ⟨a, ha, cover (i+a) visit⟩

/-- The growth branch with Northcott finiteness stated on the point space.
    No rate of convergence for heights or return frequencies is needed. -/
theorem growth_search {X : Type*} {x : ℕ → X} {height : X → ℝ}
    {E : ℕ → Prop} {b T M B C K : ℝ} {L d N₀ : ℕ} {hit : Fin d → ℕ → Prop}
    (hb : 1 ≤ b) (hT : 0 ≤ T) (hM : M ≤ T) (hC : C ≤ T)
    (hL : 0 < L) (hgap : B+1 ≤ (2*b)^L)
    (recurrence : ∀ i : ℕ, ¬ E i →
      (4*b+2)*height (x (i+1)) - M ≤ height (x (i+2))+b*height (x i))
    (endpoint : ∀ i : ℕ, E (i+L) → height (x (i+L)) ≤ B*height (x i)+C)
    (cover : ∀ i : ℕ, E i → ∃ c : Fin d, hit c i)
    (returns : ∀ c : Fin d, ∀ j : ℕ, 0 < j → {i : ℕ | hit c i ∧ hit c (i+j)}.Finite)
    (hinj : Function.Injective x)
    (northcott : ∀ t : ℝ, {p : X | height p ≤ t}.Finite)
    (hK : 1 ≤ K) (bound : ∀ i : ℕ, N₀ ≤ i → height (x (i+1)) ≤ K*height (x i)) :
    ∃ s : ℕ, Window (height ∘ x) E b T L s ∧ ∀ n : ℕ, s ≤ n → ¬ E n := by
  obtain ⟨s, cert⟩ := window_exists (h := height ∘ x) (L := L) hb hT hM recurrence
    cover returns (northcott_tail (x := x) (height := height) hinj northcott) hK bound
  exact ⟨s, cert, window_sound (h := height ∘ x) hb hT hM hC hL hgap
    recurrence endpoint cert⟩

end Q476.Growth
