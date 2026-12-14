import Mathlib

/-! A common period permits simultaneous intersection of all coordinate
conditions. Each branch contributes either all its indices or its tested
finite prefix. We store an isolated index as a pair with step zero. -/

namespace Q472.Univariate.Schedule

def entries (d limit : ℕ) (full : Finset ℕ) (test : ℕ → Bool) (b : ℕ) :
    List (ℕ × ℕ) :=
  if b ∈ full then [(b,d)] else
    ((List.range (limit + 1)).filter (fun k => test (b + d * k))).map
      (fun k => (b + d * k, 0))

def zeros (d limit : ℕ) (full : Finset ℕ) (test : ℕ → Bool) : List (ℕ × ℕ) :=
  (List.range d).flatMap (entries d limit full test)

def contains (rows : List (ℕ × ℕ)) (n : ℕ) : Prop :=
  ∃ r ∈ rows, ∃ k : ℕ, r.1 + r.2 * k = n

theorem zeros_iff {d limit : ℕ} {full : Finset ℕ} {test : ℕ → Bool}
    (hd : 0 < d)
    (hall : ∀ b < d, b ∈ full → ∀ k : ℕ, test (b + d * k) = true)
    (hbound : ∀ b < d, b ∉ full → ∀ k : ℕ, test (b + d * k) = true → k ≤ limit)
    (n : ℕ) : contains (zeros d limit full test) n ↔ test n = true := by
  constructor
  · rintro ⟨r, hr, k, rfl⟩
    obtain ⟨b, hb, he⟩ := List.mem_flatMap.mp hr
    have hbd := List.mem_range.mp hb
    unfold entries at he
    split at he
    · rename_i h
      obtain rfl := List.mem_singleton.mp he
      exact hall b hbd h k
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
      simpa using (List.mem_filter.mp hi).2
  · intro hn
    have hb := Nat.mod_lt n hd
    by_cases h : n % d ∈ full
    · refine ⟨(n % d, d), List.mem_flatMap.mpr
        ⟨n % d, List.mem_range.mpr hb, ?_⟩, n / d, Nat.mod_add_div n d⟩
      simp [entries, h]
    · have htest : test (n % d + d * (n / d)) = true := by
        rw [Nat.mod_add_div]
        exact hn
      have hle := hbound _ hb h _ htest
      refine ⟨(n, 0), List.mem_flatMap.mpr
        ⟨n % d, List.mem_range.mpr hb, ?_⟩, 0, by simp⟩
      rw [entries, ite_eq_right h]
      exact List.mem_map.mpr ⟨n / d,
        List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hle), htest⟩,
        by simp [Nat.mod_add_div]⟩

def search (d limit : ℕ) (full : Finset ℕ) (point ray : ℕ → Bool) : Bool :=
  (List.range d).any fun b =>
    if b ∈ full then ray b else
      (List.range (limit + 1)).any (fun k => point (b + d * k))

theorem search_iff {d limit : ℕ} {full : Finset ℕ} {point ray : ℕ → Bool}
    (hd : 0 < d)
    (hray : ∀ b < d, b ∈ full → (ray b = true ↔ ∃ k, point (b + d * k) = true))
    (hbound : ∀ b < d, b ∉ full → ∀ k, point (b + d * k) = true → k ≤ limit) :
    search d limit full point ray = true ↔ ∃ n, point n = true := by
  unfold search
  constructor
  · intro h
    obtain ⟨b, hb, hv⟩ := List.any_eq_true.mp h
    have hbd := List.mem_range.mp hb
    by_cases hfull : b ∈ full
    · rw [ite_eq_left hfull] at hv
      obtain ⟨k, hk⟩ := (hray b hbd hfull).mp hv
      exact ⟨b + d * k, hk⟩
    · rw [ite_eq_right hfull] at hv
      obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hv
      exact ⟨b + d * k, hk⟩
  · rintro ⟨n, hn⟩
    have hb := Nat.mod_lt n hd
    have he : point (n % d + d * (n / d)) = true := by
      rw [Nat.mod_add_div]
      exact hn
    refine List.any_eq_true.mpr ⟨n % d, List.mem_range.mpr hb, ?_⟩
    by_cases hfull : n % d ∈ full
    · rw [ite_eq_left hfull]
      exact (hray _ hb hfull).mpr ⟨n / d, he⟩
    · rw [ite_eq_right hfull]
      exact List.any_eq_true.mpr ⟨n / d,
        List.mem_range.mpr (Nat.lt_succ_of_le (hbound _ hb hfull _ he)), he⟩

end Q472.Univariate.Schedule
