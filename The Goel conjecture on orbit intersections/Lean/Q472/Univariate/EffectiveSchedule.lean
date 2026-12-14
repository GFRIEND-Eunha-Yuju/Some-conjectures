import Q472.Univariate.Schedule

/-!
One probe at local index `limit + 1` identifies the whole progressions.
The same finite description supports both zero enumeration and a second
test on the zeros. Only whole progressions require a separate ray test.
-/

namespace Q472.Univariate.EffectiveSchedule

def full (d limit : ℕ) (ok : ℕ → Bool) : Finset ℕ :=
  (Finset.range d).filter fun b => ok (b + d * (limit + 1))

def zeros (d limit : ℕ) (ok : ℕ → Bool) : List (ℕ × ℕ) :=
  Schedule.zeros d limit (full d limit ok) ok

def mixedSearch (d limit : ℕ) (ok eligible ray : ℕ → Bool) : Bool :=
  Schedule.search d limit (full d limit ok) eligible ray

def search (d limit : ℕ) (ok : ℕ → Bool) : Bool :=
  mixedSearch d limit ok ok (fun _ => true)

variable {d limit : ℕ} {ok eligible ray : ℕ → Bool}

theorem mem_full_iff
    (h : ∀ b < d, (∀ k, ok (b + d * k) = true) ∨
      (∀ k, ok (b + d * k) = true → k ≤ limit))
    {b : ℕ} (hb : b < d) :
    b ∈ full d limit ok ↔ ∀ k, ok (b + d * k) = true := by
  constructor
  · intro hmem
    rcases h b hb with hall | hbound
    · exact hall
    · exact False.elim (Nat.not_succ_le_self limit
        (hbound (limit + 1) (Finset.mem_filter.mp hmem).2))
  · intro hall
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, hall (limit + 1)⟩

theorem partial_le
    (h : ∀ b < d, (∀ k, ok (b + d * k) = true) ∨
      (∀ k, ok (b + d * k) = true → k ≤ limit))
    {b : ℕ} (hb : b < d) (hn : b ∉ full d limit ok) :
    ∀ k, ok (b + d * k) = true → k ≤ limit := by
  exact (h b hb).resolve_left (fun hall => hn ((mem_full_iff h hb).mpr hall))

theorem zeros_iff (hd : 0 < d)
    (h : ∀ b < d, (∀ k, ok (b + d * k) = true) ∨
      (∀ k, ok (b + d * k) = true → k ≤ limit))
    (m : ℕ) : Schedule.contains (zeros d limit ok) m ↔ ok m = true := by
  exact Schedule.zeros_iff (full := full d limit ok) hd
    (fun _ hb => (mem_full_iff h hb).mp) (fun _ hb => partial_le h hb) m

theorem mixedSearch_iff (hd : 0 < d)
    (h : ∀ b < d, (∀ k, ok (b + d * k) = true) ∨
      (∀ k, ok (b + d * k) = true → k ≤ limit))
    (heligible : ∀ m, eligible m = true → ok m = true)
    (hray : ∀ b < d, (∀ k, ok (b + d * k) = true) →
      (ray b = true ↔ ∃ k, eligible (b + d * k) = true)) :
    mixedSearch d limit ok eligible ray = true ↔ ∃ m, eligible m = true := by
  exact Schedule.search_iff (full := full d limit ok) (point := eligible) (ray := ray) hd
    (fun b hb hm => hray b hb ((mem_full_iff h hb).mp hm))
    (fun _ hb hn k hk => partial_le h hb hn k (heligible _ hk))

theorem search_iff (hd : 0 < d)
    (h : ∀ b < d, (∀ k, ok (b + d * k) = true) ∨
      (∀ k, ok (b + d * k) = true → k ≤ limit)) :
    search d limit ok = true ↔ ∃ m, ok m = true := by
  exact mixedSearch_iff (eligible := ok) (ray := fun _ => true) hd h
    (fun _ hm => hm) (fun _ _ hall => ⟨fun _ => ⟨0, hall 0⟩, fun _ => rfl⟩)

end Q472.Univariate.EffectiveSchedule
