import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Union

namespace Q474.Decision

/-! The flag `f r = true` selects the classes to be searched only up to
the exclusive bound `M r`. The other classes are never searched here. -/

def finiteResidues (w : ℕ) (f : ℕ → Bool) : Finset ℕ :=
  (Finset.range w).filter (fun r => f r = true)

def finiteAnswers (w : ℕ) (f : ℕ → Bool) (M : ℕ → ℕ) (test : ℕ → Bool) : Finset ℕ :=
  ((finiteResidues w f).biUnion fun r =>
    (Finset.range (M r)).image (fun m => r + w * m)).filter (fun n => test n = true)

/-- Inclusive global bound. The supremum of an empty family in ℕ is zero.
For a zero local cut the class is empty, even though its bound is `r`. -/
def finiteThreshold (w : ℕ) (f : ℕ → Bool) (M : ℕ → ℕ) : ℕ :=
  (finiteResidues w f).sup (fun r => w * (M r - 1) + r)

variable {w : ℕ} {f : ℕ → Bool} {M : ℕ → ℕ} {test : ℕ → Bool}

theorem mem_finiteResidues (r : ℕ) :
    r ∈ finiteResidues w f ↔ r < w ∧ f r = true := by
  simp [finiteResidues]

theorem mem_finiteAnswers (hw : 0 < w) (n : ℕ) :
    n ∈ finiteAnswers w f M test ↔
      f (n % w) = true ∧ n / w < M (n % w) ∧ test n = true := by
  rw [finiteAnswers, Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨r, hr, hn⟩, ht⟩
    obtain ⟨hrw, hf⟩ := (mem_finiteResidues r).mp hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrw,
      Nat.add_mul_div_left _ _ hw, Nat.div_eq_of_lt hrw, Nat.zero_add]
    exact ⟨hf, Finset.mem_range.mp hm, ht⟩
  · rintro ⟨hf, hm, ht⟩
    exact ⟨⟨n % w, (mem_finiteResidues _).mpr ⟨Nat.mod_lt n hw, hf⟩,
      Finset.mem_image.mpr ⟨n / w, Finset.mem_range.mpr hm, Nat.mod_add_div n w⟩⟩, ht⟩

theorem finiteThreshold_le_iff (b : ℕ) :
    finiteThreshold w f M ≤ b ↔
      ∀ r, r < w → f r = true → w * (M r - 1) + r ≤ b := by
  rw [finiteThreshold, Finset.sup_le_iff]
  constructor
  · exact fun h r hr hf => h r ((mem_finiteResidues r).mpr ⟨hr, hf⟩)
  · intro h r hr
    obtain ⟨hrw, hf⟩ := (mem_finiteResidues r).mp hr
    exact h r hrw hf

theorem finiteAnswers_le_threshold (hw : 0 < w) {n : ℕ}
    (hn : n ∈ finiteAnswers w f M test) : n ≤ finiteThreshold w f M := by
  obtain ⟨hf, hm, _⟩ := (mem_finiteAnswers hw n).mp hn
  have hle : n / w ≤ M (n % w) - 1 := Nat.le_sub_one_of_lt hm
  calc
    n = w * (n / w) + n % w := by rw [Nat.add_comm, Nat.mod_add_div]
    _ ≤ w * (M (n % w) - 1) + n % w :=
      Nat.add_le_add_right (Nat.mul_le_mul_left w hle) _
    _ ≤ finiteThreshold w f M :=
      (finiteThreshold_le_iff (w := w) (f := f) (M := M) _).mp le_rfl _
        (Nat.mod_lt n hw) hf

theorem finiteAnswers_card_le (hw : 0 < w) :
    (finiteAnswers w f M test).card ≤ finiteThreshold w f M + 1 := by
  have hsub : finiteAnswers w f M test ⊆ Finset.range (finiteThreshold w f M + 1) :=
    fun _ hn => Finset.mem_range.mpr (Nat.lt_succ_of_le (finiteAnswers_le_threshold hw hn))
  simpa only [Finset.card_range] using Finset.card_le_card hsub

variable {hit : ℕ → Prop}

/-- Local exclusion is required only on the finite classes. The decision
test need only be correct at the indices actually searched. -/
theorem finiteAnswers_exact (hw : 0 < w)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ r, r < w → f r = true → ∀ m, m < M r →
      (test (w * m + r) = true ↔ hit (w * m + r))) (n : ℕ) :
    n ∈ finiteAnswers w f M test ↔ f (n % w) = true ∧ hit n := by
  have he : w * (n / w) + n % w = n := by rw [Nat.add_comm, Nat.mod_add_div]
  have hc := fun hf => hcut (n % w) (Nat.mod_lt n hw) hf (n / w)
  have ht := fun hf => htest (n % w) (Nat.mod_lt n hw) hf (n / w)
  rw [he] at hc ht
  rw [mem_finiteAnswers hw]
  constructor
  · exact fun ⟨hf, hm, hy⟩ => ⟨hf, (ht hf hm).mp hy⟩
  · exact fun ⟨hf, hy⟩ => ⟨hf, hc hf hy, (ht hf (hc hf hy)).mpr hy⟩

/-- In the power problem each unsearched class is a full progression. -/
theorem allClasses_exact (hw : 0 < w)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ r, r < w → f r = true → ∀ m, m < M r →
      (test (w * m + r) = true ↔ hit (w * m + r)))
    (hfull : ∀ r, r < w → f r = false → ∀ m, hit (w * m + r)) (n : ℕ) :
    (n ∈ finiteAnswers w f M test ∨ f (n % w) = false) ↔ hit n := by
  rw [finiteAnswers_exact hw hcut htest]
  constructor
  · rintro (⟨_, hn⟩ | hf)
    · exact hn
    · have hn := hfull _ (Nat.mod_lt n hw) hf (n / w)
      rwa [Nat.add_comm, Nat.mod_add_div] at hn
  · intro hn
    cases hf : f (n % w) with
    | false => exact Or.inr rfl
    | true => exact Or.inl ⟨rfl, hn⟩

/-- Starting points for the full progressions in the power problem. -/
def fullResidues (w : ℕ) (f : ℕ → Bool) : Finset ℕ :=
  (Finset.range w).filter (fun r => f r = false)

theorem fullResidues_iff (hw : 0 < w) (n : ℕ) :
    (∃ r ∈ fullResidues w f, ∃ m : ℕ, n = r + w * m) ↔ f (n % w) = false := by
  constructor
  · rintro ⟨r, hr, m, rfl⟩
    obtain ⟨hrw, hf⟩ := Finset.mem_filter.mp hr
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Finset.mem_range.mp hrw)]
    exact hf
  · intro hf
    exact ⟨n % w, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt n hw), hf⟩,
      n / w, (Nat.mod_add_div n w).symm⟩

theorem allClasses_progressions (hw : 0 < w)
    (hcut : ∀ r, r < w → f r = true → ∀ m, hit (w * m + r) → m < M r)
    (htest : ∀ r, r < w → f r = true → ∀ m, m < M r →
      (test (w * m + r) = true ↔ hit (w * m + r)))
    (hfull : ∀ r, r < w → f r = false → ∀ m, hit (w * m + r)) (n : ℕ) :
    (n ∈ finiteAnswers w f M test ∨
      ∃ r ∈ fullResidues w f, ∃ m : ℕ, n = r + w * m) ↔ hit n := by
  rw [fullResidues_iff hw, allClasses_exact hw hcut htest hfull]

end Q474.Decision
