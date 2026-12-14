import Q476.CurveApplications

/-! Height tests for normalized orbits. The existential witness belongs to Prop.
Only the trajectory, the target predicate and exact comparisons are evaluated. -/

namespace Q476.CurveModels

open Q476.Algo

variable {Y : Type*}

def HeightEvidence (x : ℕ → Y) (hit : Y → Bool) (above : ℕ → Bool) : Prop :=
  ∃ (h : Y → ℝ) (C T : ℝ),
    (∀ B : ℝ, Set.Finite {z | h z ≤ B}) ∧
    (∀ n, hit (x n) = true → h (x n) ≤ T) ∧
    (∀ n, above n = true ↔ T < h (x n)) ∧ 2 * C ≤ T ∧
    ((∀ n, 3 / 2 * h (x n) - C ≤ h (x (n + 1))) ∨
     (∀ n, 3 / 2 * h (x n) - C ≤ h (x (2 * n)) ∧
           3 / 2 * h (x n) - C ≤ h (x (2 * n + 1))))

theorem HeightEvidence.terminates {x : ℕ → Y} {hit : Y → Bool} {above : ℕ → Bool}
    (e : HeightEvidence x hit above) :
    (∃ i j : ℕ, i < j ∧ x i = x j) ∨ ∃ N, CurveDoubling.block above N = true := by
  obtain ⟨h, C, T, northcott, _, compareHeight, _, _⟩ := e
  rcases CurveDegree.repeat_or_eventually_gt x h northcott T with rep | ⟨M, high⟩
  · exact Or.inl rep
  · exact Or.inr (CurveDoubling.block_exists above
      ⟨M, fun n hn => (compareHeight n).mpr (high n hn)⟩)

theorem HeightEvidence.safe {x : ℕ → Y} {hit : Y → Bool} {above : ℕ → Bool}
    (e : HeightEvidence x hit above)
    (N : ℕ) (stop : CurveDoubling.block above N = true) :
    ∀ n ≥ N, hit (x n) ≠ true := by
  obtain ⟨h, C, T, _, bounded, compareHeight, threshold, growth⟩ := e
  obtain ⟨positive, seed⟩ := (CurveDoubling.block_iff above N).mp stop
  intro n hn yes
  apply not_lt_of_ge (bounded n yes)
  rcases growth with single | double
  · have start := (compareHeight N).mp (seed N le_rfl (by omega))
    exact (CurveDegree.permanent_escape x h C T single threshold start n hn).1
  · exact CurveDoubling.permanent_escape (fun m => h (x m)) C T double threshold positive
      (fun m hm small => (compareHeight m).mp (seed m hm small)) n hn

def solveHeight [DecidableEq Y] (x : ℕ → Y) (hit : Y → Bool) (above : ℕ → Bool)
    (step : ∀ i j, x i = x j → x (i + 1) = x (j + 1))
    (e : HeightEvidence x hit above) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (x n) = true} :=
  CurveSearch.solve x hit (CurveDoubling.block above) step e.terminates e.safe

/-- A translation chart, a finite family of maps, a single height test,
or twelve height tests for the elliptic case. -/
inductive Model {Z : Type*} (u : Z → Z) (Q : Z) (hit : Z → Bool) where
  | fixed (same : u Q = Q)
  | finite (family : Set (Z → Z)) (small : family.Finite)
      (one : id ∈ family) (closed : ∀ f ∈ family, f ∘ u ∈ family)
  | height (above : ℕ → Bool)
      (evidence : HeightEvidence (fun n => u^[n] Q) hit above)
  | elliptic (above : ℕ → ℕ → Bool)
      (evidence : ∀ r < 12,
        HeightEvidence (fun n => u^[12 * n + r] Q) hit (above r))
  | line (coordinate : Z → ℚ) (targets : List ℚ)
      (atZero : coordinate Q = 0)
      (shift : ∀ n : ℕ, coordinate (u (u^[n] Q)) = coordinate (u^[n] Q) + 1)
      (members : ∀ n : ℕ, hit (u^[n] Q) = true → coordinate (u^[n] Q) ∈ targets)

/-- Only the projected targets need to be listed. Evaluate each candidate
on the given forward orbit, even when the projection has collisions. -/
def lineAnswer (u : Y → Y) (Q : Y) (targets : List ℚ)
    (hit : Y → Bool) : List (ℕ × ℕ) :=
  let candidates : List ℕ := targets.map (fun z => z.num.toNat)
  (candidates.filter (fun n : ℕ => hit (u^[n] Q))).map (fun n : ℕ => (n, 0))

theorem lineAnswer_correct (u : Y → Y) (Q : Y) (hit : Y → Bool)
    (coordinate : Y → ℚ) (targets : List ℚ)
    (atZero : coordinate Q = 0)
    (shift : ∀ n : ℕ, coordinate (u (u^[n] Q)) = coordinate (u^[n] Q) + 1)
    (members : ∀ n : ℕ, hit (u^[n] Q) = true → coordinate (u^[n] Q) ∈ targets) (n : ℕ) :
    Covers (lineAnswer u Q targets hit) n ↔ hit (u^[n] Q) = true := by
  have orbit : coordinate (u^[n] Q) = (n : ℚ) := by
    induction n with
    | zero => simpa using atZero
    | succ n ih => rw [Function.iterate_succ_apply', shift, ih, Nat.cast_succ]
  unfold lineAnswer
  constructor
  · rintro ⟨p, hp, t, ht⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    have eq : n = i := by simpa using ht
    rw [eq]
    exact (List.mem_filter.mp hi).2
  · intro yes
    refine ⟨(n, 0), List.mem_map.mpr ⟨n, ?_, rfl⟩, 0, rfl⟩
    refine List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, members n yes, ?_⟩, yes⟩
    simp [orbit]

theorem orbitStep (u : Y → Y) (Q : Y) (d r : ℕ) (i j : ℕ)
    (same : u^[d * i + r] Q = u^[d * j + r] Q) :
    u^[d * (i + 1) + r] Q = u^[d * (j + 1) + r] Q := by
  have f (n : ℕ) : d * (n + 1) + r = d + (d * n + r) := by
    rw [Nat.mul_succ, Nat.add_comm (d * n) d, Nat.add_assoc]
  rw [f i, f j]
  simpa only [← Function.iterate_add_apply] using congrArg (u^[d]) same

def Model.solve [DecidableEq Y] {u : Y → Y} {Q : Y} {hit : Y → Bool}
    (model : Model u Q hit) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ hit (u^[n] Q) = true} := by
  cases model with
  | fixed same => exact CurveApplications.fixed same hit
  | finite family small one closed =>
    exact CurveApplications.finiteOrder u Q hit family small one closed
  | line coordinate targets atZero shift members =>
    exact ⟨lineAnswer u Q targets hit,
      lineAnswer_correct u Q hit coordinate targets atZero shift members⟩
  | height above e =>
    refine solveHeight (fun n => u^[n] Q) hit above ?_ e
    intro i j same
    change u^[i] Q = u^[j] Q at same
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', same]
  | elliptic above e =>
    let answers := fun (r : ℕ) (hr : r < 12) =>
      solveHeight (fun n => u^[12 * n + r] Q) hit (above r)
        (orbitStep u Q 12 r) (e r hr)
    let classes := fun r => if hr : r < 12 then (answers r hr).val else []
    refine ⟨mergeResidues 0 12 classes, ?_⟩
    have correct : ∀ r < 12, ∀ m : ℕ,
        Covers (classes r) m ↔ hit (u^[0 + r + 12 * m] Q) = true := by
      intro r hr m
      change Covers (if h' : r < 12 then (answers r h').val else []) m ↔ _
      rw [dif_pos hr, Nat.zero_add, Nat.add_comm r (12 * m)]
      exact (answers r hr).property m
    intro n
    exact (mergeResidues_correct 0 12 classes (fun i => hit (u^[i] Q))
      (by decide) correct n).trans (and_iff_right (Nat.zero_le n))

end Q476.CurveModels
