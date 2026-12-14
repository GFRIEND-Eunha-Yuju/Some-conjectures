import Q474.Decision.Periodic

namespace Q474.Decision

theorem PeriodicTable.step (a : PeriodicTable) (n : ℕ) (hn : a.cut ≤ n) :
    a.accept (n + a.period) = a.accept n := by
  have h : a.cut ≤ n + a.period := Nat.le_trans hn (Nat.le_add_right _ _)
  simp [accept, Nat.not_lt_of_le hn, Nat.not_lt_of_le h, Nat.add_mod_right]

/-- Upper bound for the cut over a finite list of residue classes. -/
def commonCut (a : ℕ → PeriodicTable) : ℕ → ℕ
  | 0 => 0
  | k + 1 => max (commonCut a k) (a k).cut

/-- A common multiple computed by ordinary multiplication. -/
def commonPeriod (a : ℕ → PeriodicTable) : ℕ → ℕ
  | 0 => 1
  | k + 1 => commonPeriod a k * (a k).period

theorem cut_le_common (a : ℕ → PeriodicTable) {r w : ℕ} (hr : r < w) :
    (a r).cut ≤ commonCut a w := by
  induction w with
  | zero => exact False.elim (Nat.not_lt_zero r hr)
  | succ k ih =>
    rw [commonCut]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h | h
    · subst r
      exact le_max_right _ _
    · exact le_trans (ih h) (le_max_left _ _)

theorem period_dvd_common (a : ℕ → PeriodicTable) {r w : ℕ} (hr : r < w) :
    (a r).period ∣ commonPeriod a w := by
  induction w with
  | zero => exact False.elim (Nat.not_lt_zero r hr)
  | succ k ih =>
    rw [commonPeriod]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with h | h
    · subst r
      exact ⟨_, Nat.mul_comm _ _⟩
    · obtain ⟨u, hu⟩ := ih h
      exact ⟨u * (a k).period, by rw [hu, Nat.mul_assoc]⟩

theorem commonPeriod_pos {a : ℕ → PeriodicTable} {w : ℕ}
    (h : ∀ r, r < w → 0 < (a r).period) : 0 < commonPeriod a w := by
  induction w with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [commonPeriod]
    exact Nat.mul_pos (ih fun r hr => h r (Nat.lt_succ_of_lt hr)) (h k (Nat.lt_succ_self k))

def readClass (w : ℕ) (a : ℕ → PeriodicTable) (n : ℕ) : Bool :=
  (a (n % w)).accept (n / w)

theorem readClass_step {w : ℕ} (hw : 0 < w) (a : ℕ → PeriodicTable)
    (n : ℕ) (hn : commonCut a w * w ≤ n) :
    readClass w a (n + w * commonPeriod a w) = readClass w a n := by
  have hr := Nat.mod_lt n hw
  have hm := le_trans (cut_le_common a hr) ((Nat.le_div_iff_mul_le hw).mpr hn)
  unfold readClass
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ hw]
  obtain ⟨k, hk⟩ := period_dvd_common a hr
  rw [hk]
  exact repeat_period (a (n % w)).step hm k

/-- Reassemble the classes `n = w * m + r` in the original numbering. -/
def mergeClasses (w : ℕ) (a : ℕ → PeriodicTable) : PeriodicTable :=
  tabulate (commonCut a w * w) (w * commonPeriod a w) (readClass w a)

theorem mergeClasses_correct {w : ℕ} (hw : 0 < w) {a : ℕ → PeriodicTable}
    (hp : ∀ r, r < w → 0 < (a r).period) (n : ℕ) :
    (mergeClasses w a).accept n = (a (n % w)).accept (n / w) :=
  tabulate_correct (Nat.mul_pos hw (commonPeriod_pos hp)) (readClass_step hw a) n

theorem mergeClasses_iff {w : ℕ} (hw : 0 < w) {a : ℕ → PeriodicTable}
    (hp : ∀ r, r < w → 0 < (a r).period) {hit : ℕ → Prop}
    (hs : ∀ r, r < w → ∀ m, (a r).accept m = true ↔ hit (w * m + r))
    (n : ℕ) : (mergeClasses w a).accept n = true ↔ hit n := by
  rw [mergeClasses_correct hw hp, hs _ (Nat.mod_lt n hw)]
  rw [Nat.add_comm (w * (n / w)), Nat.mod_add_div]

end Q474.Decision
