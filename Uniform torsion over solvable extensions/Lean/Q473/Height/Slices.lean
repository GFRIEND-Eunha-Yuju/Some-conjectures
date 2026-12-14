import Mathlib

/-!
# Fiber-power slices in the point-count argument of §3.1

The spaces consist of geometric points. Rational tuples are distinguished
subsets, and the possible rational last coordinates form a type over each
base point. Bounds are tested on arbitrary finite lists of distinct points.
-/

namespace Q473.Height

universe u v

/-- The locus where the entire geometric fiber lies in the given set. -/
def wholeFiberLocus {E B : Type*} (p : E → B) (Z : Set E) : Set B :=
  (p '' Zᶜ)ᶜ

theorem mem_wholeFiberLocus_iff {E B : Type*} {p : E → B} {Z : Set E} {x : B} :
    x ∈ wholeFiberLocus p Z ↔ ∀ y, p y = x → y ∈ Z := by
  constructor
  · intro h y hy
    by_contra hyZ
    exact h ⟨y, hyZ, hy⟩
  · rintro h ⟨y, hyZ, hy⟩
    exact hyZ (h y hy)

theorem isClosed_wholeFiberLocus {E B : Type*} [TopologicalSpace E]
    [TopologicalSpace B] {p : E → B} (hp : IsOpenMap p)
    {Z : Set E} (hZ : IsClosed Z) : IsClosed (wholeFiberLocus p Z) :=
  (hp _ hZ.isOpen_compl).isClosed_compl

theorem outside_wholeFiberLocus {E B : Type*} (p : E → B)
    {Z : Set E} {y : E} (hy : y ∉ Z) : p y ∉ wholeFiberLocus p Z :=
  fun h => hy (mem_wholeFiberLocus_iff.mp h y rfl)

/-- Rational last coordinates can be appended over the same base point. -/
structure SliceTower (X : ℕ → Type u) where
  base : ∀ n, X n → X 0
  base_zero : ∀ b, base 0 b = b
  forget : ∀ n, X (n + 1) → X n
  base_forget : ∀ n y, base n (forget n y) = base (n + 1) y
  rational : ∀ n, Set (X n)
  points : X 0 → Type v
  append : ∀ n (x : X n), points (base n x) → X (n + 1)
  forget_append : ∀ n x a, forget n (append n x a) = x
  append_injective : ∀ n x, Function.Injective (append n x)
  append_rational : ∀ n x, x ∈ rational n → ∀ a, append n x a ∈ rational (n + 1)

namespace SliceTower

variable {X : ℕ → Type u} (T : SliceTower.{u,v} X)

def Large (b : X 0) (threshold : ℕ) : Prop :=
  ∃ k : ℕ, threshold < k ∧ ∃ f : Fin k → T.points b, Function.Injective f

def largeTuples (n threshold : ℕ) : Set (X n) :=
  {x | x ∈ T.rational n ∧ T.Large (T.base n x) threshold}

def UniformBound : Prop :=
  ∃ bound : ℕ, ∀ b ∈ T.rational 0, ∀ k : ℕ,
    ∀ f : Fin k → T.points b, Function.Injective f → k ≤ bound

variable [∀ n, TopologicalSpace (X n)]

def DenseAt (n : ℕ) : Prop :=
  ∀ threshold, Dense (T.largeTuples n threshold)

/-- Input from induction on the dimension of the base. -/
def ProperBaseBounds : Prop :=
  ∀ Z : Set (X 0), IsClosed Z → (∃ b, b ∉ Z) →
    ∃ bound : ℕ, ∀ b ∈ T.rational 0, b ∈ Z → ¬ T.Large b bound

/-- Input from induction on fiber dimension. The bound may depend on the
closed set but is uniform in the prefix of the tuple. -/
def ProperSliceBounds : Prop :=
  ∀ n (Z : Set (X (n + 1))), IsClosed Z → (∃ y, y ∉ Z) →
    ∃ bound : ℕ, ∀ x ∈ T.rational n, x ∉ wholeFiberLocus (T.forget n) Z →
      ∀ k : ℕ, ∀ f : Fin k → X (n + 1), Function.Injective f →
        (∀ i, T.forget n (f i) = x ∧ f i ∈ T.rational (n + 1) ∧ f i ∈ Z) →
        k ≤ bound

theorem denseAt_zero (hbase : T.ProperBaseBounds) (hu : ¬ T.UniformBound) :
    T.DenseAt 0 := by
  intro threshold x
  by_contra hx
  obtain ⟨bound, hbound⟩ :=
    hbase (closure (T.largeTuples 0 threshold)) isClosed_closure ⟨x, hx⟩
  apply hu
  refine ⟨max threshold bound, ?_⟩
  intro b hb k f hf
  by_contra! hk
  have hlarge : T.Large b threshold :=
    ⟨k, lt_of_le_of_lt (le_max_left _ _) hk, f, hf⟩
  have hmem : b ∈ T.largeTuples 0 threshold :=
    ⟨hb, by rw [T.base_zero]; exact hlarge⟩
  exact hbound b hb (subset_closure hmem)
    ⟨k, lt_of_le_of_lt (le_max_right _ _) hk, f, hf⟩

theorem denseAt_succ (hslices : T.ProperSliceBounds) (n : ℕ)
    (hopen : IsOpenMap (T.forget n)) (hdense : T.DenseAt n) :
    T.DenseAt (n + 1) := by
  intro threshold y
  by_contra hy
  let Z := closure (T.largeTuples (n + 1) threshold)
  have hZ : IsClosed Z := isClosed_closure
  obtain ⟨bound, hbound⟩ := hslices n Z hZ ⟨y, hy⟩
  have hsub : T.largeTuples n (max threshold bound) ⊆
      wholeFiberLocus (T.forget n) Z := by
    rintro x ⟨hx, k, hk, f, hf⟩
    by_contra hproper
    have hle : k ≤ bound := by
      apply hbound x hx hproper k (T.append n x ∘ f) ((T.append_injective n x).comp hf)
      intro i
      have hr := T.append_rational n x hx (f i)
      refine ⟨T.forget_append n x (f i), hr, ?_⟩
      apply subset_closure (s := T.largeTuples (n + 1) threshold)
      refine ⟨hr, ?_⟩
      change T.Large (T.base (n + 1) (T.append n x (f i))) threshold
      rw [← T.base_forget, T.forget_append]
      exact ⟨k, lt_of_le_of_lt (le_max_left _ _) hk, f, hf⟩
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right _ _) hk)) hle
  exact outside_wholeFiberLocus (T.forget n) (Z := Z) hy
    (closure_minimal hsub (isClosed_wholeFiberLocus hopen hZ)
      (hdense (max threshold bound) (T.forget n y)))

/-- Large fibers give dense rational tuples at every order and every threshold. -/
theorem denseAt_all (hbase : T.ProperBaseBounds) (hslices : T.ProperSliceBounds)
    (hopen : ∀ n, IsOpenMap (T.forget n)) (hu : ¬ T.UniformBound) :
    ∀ n, T.DenseAt n := by
  intro n
  induction n with
  | zero => exact T.denseAt_zero hbase hu
  | succ n ih => exact T.denseAt_succ hslices n (hopen n) ih

/-- Non-density at a single fiber power suffices for the uniform bound. -/
theorem uniformBound_of_not_dense (hbase : T.ProperBaseBounds)
    (hslices : T.ProperSliceBounds) (hopen : ∀ n, IsOpenMap (T.forget n))
    (hpower : ∃ n, ¬ Dense (T.rational n)) : T.UniformBound := by
  by_contra hu
  obtain ⟨n, hn⟩ := hpower
  apply hn
  have hsub : T.largeTuples n 0 ⊆ T.rational n := fun _ h => h.1
  intro x
  exact closure_mono hsub (T.denseAt_all hbase hslices hopen hu n 0 x)

end SliceTower

end Q473.Height
