import Q476.CurveOrbitModel
import Q476.AlgoRun

/-! A curve calculation directly on the original points. The geometric
normalization supplies no data to the resulting program. -/

namespace Q476.CurveCheckedData

open Q476.Algo Q476.CurveReachable

inductive Outcome where
  | whole
  | cutoff (N : ℕ)
  | cycle (p d : ℕ)

variable {X Y : Type*}

def Outcome.Valid (y : ℕ → Y) (mark : ℕ → Bool) : Outcome → Prop
  | .whole => ∀ n, mark n = true
  | .cutoff N => ∀ n ≥ N, mark n ≠ true
  | .cycle p d => 0 < d ∧ y p = y (p + d)

def Outcome.entire : Outcome → Bool
  | .whole => true
  | _ => false

theorem Outcome.all (y : ℕ → Y) (test : Y → Bool) (onto : Function.Surjective y)
    (o : Outcome) (valid : Outcome.Valid y (fun n => test (y n)) o)
    (whole : o.entire = true) (z : Y) : test z = true := by
  obtain ⟨n, rfl⟩ := onto z
  cases o with
  | whole => exact valid n
  | cutoff | cycle => simp [Outcome.entire] at whole

theorem Outcome.finite (y : ℕ → Y) (test : Y → Bool) (onto : Function.Surjective y)
    (next : ∀ m n, y m = y n → y (m + 1) = y (n + 1))
    (o : Outcome) (valid : Outcome.Valid y (fun n => test (y n)) o)
    (proper : o.entire ≠ true) : Set.Finite {z | test z = true} := by
  cases o with
  | whole => exact (proper rfl).elim
  | cutoff N =>
    apply ((Set.finite_Iio N).image y).subset
    intro z hz
    obtain ⟨n, rfl⟩ := onto z
    exact ⟨n, lt_of_not_ge (fun hn => valid n hn hz), rfl⟩
  | cycle p d =>
    obtain ⟨hd, rep⟩ := valid
    apply ((Set.finite_Iio (p + d)).image y).subset
    intro z _
    obtain ⟨n, rfl⟩ := onto z
    by_cases early : n < p
    · exact ⟨n, lt_of_lt_of_le early (Nat.le_add_right _ _), rfl⟩
    refine ⟨p + (n - p) % d, ?_, ?_⟩
    · change p + (n - p) % d < p + d
      have := Nat.mod_lt (n - p) hd
      omega
    have eq := repeat_periodic y next p d rep ((n - p) % d) ((n - p) / d)
    rw [Nat.add_assoc, Nat.mod_add_div, Nat.add_sub_of_le (le_of_not_gt early)] at eq
    exact eq.symm

def Outcome.answer (y : ℕ → Y) (test : Y → Bool)
    (next : ∀ m n, y m = y n → y (m + 1) = y (n + 1))
    (o : Outcome) (valid : Outcome.Valid y (fun n => test (y n)) o) :
    {a : List (ℕ × ℕ) // ∀ n, Covers a n ↔ test (y n) = true} := by
  cases o with
  | whole => exact ⟨allTimes, fun n => iff_of_true (covers_allTimes n) (valid n)⟩
  | cutoff N =>
    exact ⟨hitPrefix (fun n => test (y n)) N, hitPrefix_correct_of_avoid _ N valid⟩
  | cycle p d =>
    exact ⟨repeatAnswer (fun n => test (y n)) p d,
      repeatAnswer_correct y next p d valid.1 valid.2 test⟩

def data [DecidableEq X] (x : ℕ → X) (hit : X → Bool) (i j : ℕ) (hj : 0 < j)
    (g : X → Option X) (legal : ∀ n, g (x n) = some (x (n + 1)))
    (result : ∀ r < j, {o : Outcome // Outcome.Valid (fun n => x (i + j * n))
      (fun n => hit (x (i + j * n + r))) o}) :
    CurveReduction.Data x hit i j := by
  let f := fun P => (g P).getD P
  let u := f^[j]
  let Q := start u (x i)
  let y := fun n : ℕ => (step u (x i))^[n] Q
  let π := fun r : ℕ => fun z : Orbit u (x i) => f^[r] z.val
  have proj : CurveLift.ProjectionData g (step u (x i)) π j := by
    refine ⟨hj, fun _ => rfl, ?_⟩
    intro r _ z p hp
    change g (f^[r] z.val) = some p at hp
    change p = f^[r + 1] z.val
    rw [Function.iterate_succ_apply']
    exact (show (g (f^[r] z.val)).getD (f^[r] z.val) = p by rw [hp]; rfl).symm
  have first : π 0 Q = x i := rfl
  have onto : Function.Surjective y := by
    intro z
    obtain ⟨n, hn⟩ := z.property
    exact ⟨n, Subtype.ext ((CurveOrbitModel.trajectory u (x i) n).trans hn)⟩
  have next : ∀ m n, y m = y n → y (m + 1) = y (n + 1) := by
    intro m n he
    unfold y at *
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', he]
  have valid (r : ℕ) (hr : r < j) :
      Outcome.Valid y (fun n => hit (π r (y n))) (result r hr).val := by
    have mark : (fun n => hit (π r (y n))) = (fun n => hit (x (i + j * n + r))) :=
      funext fun n => congrArg hit (proj.project legal first n hr.le).symm
    have base (n : ℕ) : (y n).val = x (i + j * n) :=
      (proj.project legal first n (Nat.zero_le j)).symm
    rw [mark]
    have h := (result r hr).property
    cases e : (result r hr).val with
    | whole | cutoff => rw [e] at h; exact h
    | cycle p d =>
      rw [e] at h
      exact ⟨h.1, Subtype.ext ((base p).trans (h.2.trans (base (p + d)).symm))⟩
  refine ⟨Orbit u (x i), g, step u (x i), π, Q, proj, legal, first,
    fun r => if hr : r < j then (result r hr).val.entire else false, ?_, ?_, ?_⟩
  · intro r hr h
    exact Outcome.all y (fun z => hit (π r z)) onto _ (valid r hr)
      (by simpa only [dite_eq_left hr] using h)
  · intro r hr h
    exact Outcome.finite y (fun z => hit (π r z)) onto next _ (valid r hr)
      (by simpa only [dite_eq_left hr] using h)
  · intro r hr _
    exact Outcome.answer y (fun z => hit (π r z)) next _ (valid r hr)

end Q476.CurveCheckedData
