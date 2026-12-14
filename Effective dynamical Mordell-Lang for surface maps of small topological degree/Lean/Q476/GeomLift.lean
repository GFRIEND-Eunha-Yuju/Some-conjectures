import Mathlib

/-!
Section 2. The points of X have chosen homogeneous representatives and the line
bundle fibres have compatible trivializations. Evaluation of an ambient
polynomial over K can take values in an extension L. The geometric restriction
theorem enters through eventual surjectivity onto the twisted sections.
-/

namespace Q476.GeomLift

variable {K L X J : Type*} [Field K] [Field L] [Algebra K L]

section FixedDegree

variable {P I : Type*} [AddCommGroup P] [Module K P]

/-- The full space of polynomial tuples satisfying the cross equations on X. -/
def solutions (ev : X → P →ₗ[K] L) (y : X → J → L) (power : ℕ) :
    Submodule K (J → P) where
  carrier := {v | ∀ x i j, ev x (v i) * y x j ^ power = ev x (v j) * y x i ^ power}
  zero_mem' := by
    intro x i j
    simp
  add_mem' := by
    intro v w hv hw x i j
    simp only [Pi.add_apply, map_add, add_mul, hv x i j, hw x i j]
  smul_mem' := by
    intro c v hv x i j
    simp only [Pi.smul_apply, map_smul, Algebra.smul_def, mul_assoc, hv x i j]

/-- Each evaluation at a fixed point and coordinate is linear on the solution space. -/
def coordinate (S : Submodule K (J → P)) (ev : P →ₗ[K] L) (j : J) :
    S →ₗ[K] L where
  toFun v := ev (v.val j)
  map_add' v w := map_add ev (v.val j) (w.val j)
  map_smul' c v := map_smul ev c (v.val j)

/-- A common zero of the basis vectors is a common zero of all solutions.
The witnessing basis index and coordinate may depend on the point. -/
theorem basis_detects_iff {S : Submodule K (J → P)}
    (basis : Module.Basis I K S) (ev : P →ₗ[K] L) :
    (∃ i j, ev ((basis i).val j) ≠ 0) ↔ ∃ v : S, ∃ j, ev (v.val j) ≠ 0 := by
  constructor
  · rintro ⟨i, j, hij⟩
    exact ⟨basis i, j, hij⟩
  · rintro ⟨v, j, hv⟩
    by_contra h
    have hz : coordinate S ev j = 0 := by
      apply basis.ext
      intro i
      change ev ((basis i).val j) = 0
      exact Classical.byContradiction fun hi => h ⟨i, j, hi⟩
    exact hv (congrArg (fun f : S →ₗ[K] L => f v) hz)

/-- Lifts of the individual products automatically satisfy all cross equations. -/
theorem pure_power_lift (ev : X → P →ₗ[K] L) (y : X → J → L)
    (power : ℕ) (s : X → L)
    (lift : ∀ j, ∃ p : P, ∀ x, ev x p = s x * y x j ^ power) :
    ∃ v : solutions ev y power, ∀ x j, ev x (v.val j) = s x * y x j ^ power := by
  choose p hp using lift
  have hmem : p ∈ solutions ev y power := by
    intro x i j
    rw [hp i x, hp j x, mul_right_comm]
  exact ⟨⟨p, hmem⟩, fun x j => hp j x⟩

end FixedDegree

/-- Multiplication of sections gives all positive powers, without a degree-zero hypothesis. -/
theorem section_power (sections : ℕ → Set (X → L))
    (product : ∀ a b, ∀ s ∈ sections a, ∀ t ∈ sections b,
      (fun x => s x * t x) ∈ sections (a + b))
    {d : ℕ} {s : X → L} (hs : s ∈ sections d) (n : ℕ) :
    (fun x => s x ^ (n + 1)) ∈ sections (d * (n + 1)) := by
  induction n with
  | zero => simpa using hs
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using product _ _ _ ih _ hs

section Search

variable {P : ℕ → Type*} [∀ m, AddCommGroup (P m)] [∀ m, Module K (P m)]
    {I : ℕ → Type*}

/-- One positive degree works simultaneously at every point where some original
section is nonzero. The threshold in the restriction theorem is only existential. -/
theorem common_degree (ev : ∀ m, X → P m →ₗ[K] L) (y : X → J → L)
    (hy : ∀ x, ∃ j, y x j ≠ 0) (e : ℕ)
    (basis : ∀ m, Module.Basis (I m) K (solutions (ev m) y (m * (e + 1))))
    (sections twisted : ℕ → Set (X → L))
    (product : ∀ a b, ∀ s ∈ sections a, ∀ t ∈ sections b,
      (fun x => s x * t x) ∈ sections (a + b))
    (twist : ∀ m, ∀ s ∈ sections m, ∀ j,
      (fun x => s x * y x j ^ (m * (e + 1))) ∈ twisted m)
    (restriction : ∃ N, ∀ m ≥ N, ∀ t ∈ twisted m, ∃ p : P m, ∀ x, ev m x p = t x)
    {d : ℕ} (hd : 0 < d) :
    ∃ m, 0 < m ∧ ∀ x, (∃ s ∈ sections d, s x ≠ 0) →
      ∃ i j, ev m x ((basis m i).val j) ≠ 0 := by
  obtain ⟨N, hN⟩ := restriction
  have hlarge : N ≤ d * (N + 1) := by
    calc
      N ≤ N + 1 := Nat.le_succ N
      _ = 1 * (N + 1) := (one_mul _).symm
      _ ≤ d * (N + 1) := Nat.mul_le_mul_right _ hd
  refine ⟨d * (N + 1), Nat.mul_pos hd (Nat.succ_pos N), ?_⟩
  rintro x ⟨s, hs, hsx⟩
  have hpow := section_power sections product hs N
  obtain ⟨v, hv⟩ := pure_power_lift (ev (d * (N + 1))) y (d * (N + 1) * (e + 1))
    (fun z => s z ^ (N + 1)) (fun j => hN _ hlarge _ (twist _ _ hpow j))
  obtain ⟨j, hj⟩ := hy x
  apply (basis_detects_iff (basis (d * (N + 1))) (ev (d * (N + 1)) x)).mpr
  refine ⟨v, j, ?_⟩
  rw [hv x j]
  exact mul_ne_zero (pow_ne_zero _ hsx) (pow_ne_zero _ hj)

end Search

/-- Apply to the point predicates in `common_degree`. The first test seeks a
nonempty open set, and the second tests for an empty common zero set. -/
theorem searches_terminate {initial : X → Prop} {detected : ℕ → X → Prop}
    (coverage : ∃ m, 0 < m ∧ ∀ x, initial x → detected m x) :
    ((∃ x, initial x) → ∃ m, 0 < m ∧ ∃ x, detected m x) ∧
    ((∀ x, initial x) → ∃ m, 0 < m ∧ ∀ x, detected m x) := by
  obtain ⟨m, hm, h⟩ := coverage
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨m, hm, x, h x hx⟩
  · exact fun hall => ⟨m, hm, fun x => h x (hall x)⟩

/-- The search needs a decision procedure for each degree. Its executable
argument list does not contain a threshold for eventual surjectivity. -/
def firstPositive (test : ℕ → Prop) [DecidablePred test]
    (success : ∃ m, 0 < m ∧ test m) :
    {m : ℕ // 0 < m ∧ test m ∧ ∀ n, 0 < n → test n → m ≤ n} :=
  ⟨Nat.find success, (Nat.find_spec success).1, (Nat.find_spec success).2,
    fun _ hn htest => Nat.find_min' success ⟨hn, htest⟩⟩

end Q476.GeomLift
