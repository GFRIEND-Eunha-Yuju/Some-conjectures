import Mathlib

/-! Section 6. Geometric components may include singletons. A positive gap j
    always uses its successive legal domain. The map outside it is immaterial. -/

namespace Q476.Growth

/-- Two infinite families of points, at the starts and the ends, give the
    inclusion and dominance tests on the same component. For a curve the
    density hypothesis follows from finiteness of proper closed subsets. -/
theorem detect_of_dense_returns {X : Type*} [TopologicalSpace X]
    {x : ℕ → X} {d : ℕ} {component : Fin d → Set X}
    {domain : ℕ → Set X} {iterate : ℕ → X → X} {curveCheck : ℕ → ℕ → Bool}
    (closed : ∀ c : Fin d, IsClosed (component c))
    (proper : ∀ c : Fin d, ∀ S : Set X, S ⊆ component c → IsClosed S →
      S ≠ component c → S.Finite)
    (legal : ∀ i j : ℕ, 0 < j → x i ∈ domain j)
    (orbit : ∀ i j : ℕ, 0 < j → iterate j (x i) = x (i+j))
    (continuous : ∀ j : ℕ, 0 < j → ContinuousOn (iterate j) (domain j))
    (accept : ∀ c : Fin d, (component c).Infinite → ∀ i j : ℕ, 0 < j → x i ∈ component c →
      x i ∈ domain j → Set.MapsTo (iterate j) (component c ∩ domain j) (component c) →
      component c ⊆ closure (iterate j '' (component c ∩ domain j)) →
      curveCheck i j = true) :
    Function.Injective x → ∀ c : Fin d, ∀ j : ℕ, 0 < j →
      {i : ℕ | x i ∈ component c ∧ x (i+j) ∈ component c}.Infinite →
      ∃ i : ℕ, curveCheck i j = true := by
  intro inj c j hj infinite
  let times := {i : ℕ | x i ∈ component c ∧ x (i+j) ∈ component c}
  have dense : ∀ S : Set X, S ⊆ component c → S.Infinite → closure S = component c := by
    intro S sub inf
    by_contra ne
    exact inf ((proper c (closure S) (closure_minimal sub (closed c))
      isClosed_closure ne).subset subset_closure)
  have denseStart : closure (x '' times) = component c := by
    apply dense
    · rintro _ ⟨i, hi, rfl⟩
      exact hi.1
    · exact infinite.image inj.injOn
  have denseEnd : closure ((fun i => x (i+j)) '' times) = component c := by
    apply dense
    · rintro _ ⟨i, hi, rfl⟩
      exact hi.2
    · have shift : Function.Injective (fun i : ℕ => x (i+j)) := by
        intro i k eq
        exact Nat.add_right_cancel (inj eq)
      exact infinite.image shift.injOn
  obtain ⟨i, hi⟩ := infinite.nonempty
  have curve : (component c).Infinite := by
    rw [← denseStart]
    exact (infinite.image inj.injOn).mono subset_closure
  refine ⟨i, accept c curve i j hj hi.1 (legal i j hj) ?_ ?_⟩
  · have contained : x '' times ⊆ domain j := by
      rintro _ ⟨n, _, rfl⟩
      exact legal n j hj
    intro p hp
    have mem : p ∈ closure (x '' times) := by rw [denseStart]; exact hp.1
    have localCont := (continuous j hj p hp.2).mono contained
    rw [← denseEnd]
    apply localCont.mem_closure mem
    rintro _ ⟨n, hn, rfl⟩
    exact ⟨n, hn, (orbit n j hj).symm⟩
  · calc
      component c = closure ((fun n => x (n+j)) '' times) := denseEnd.symm
      _ ⊆ closure (iterate j '' (component c ∩ domain j)) := by
        apply closure_mono
        rintro _ ⟨n, hn, rfl⟩
        exact ⟨x n, ⟨hn.1, legal n j hj⟩, orbit n j hj⟩

end Q476.Growth
