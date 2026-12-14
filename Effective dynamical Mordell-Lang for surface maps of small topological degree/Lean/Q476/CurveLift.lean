import Mathlib

namespace Q476.CurveLift

variable {X Y : Type*}

/-- The points of the normalization form Y. The projection at time zero is
the normalization map into X, and the projection at time j uses the return u.
The partial map g may be undefined away from the specified orbit. -/
structure ProjectionData (g : X → Option X) (u : Y → Y) (π : ℕ → Y → X) (j : ℕ) : Prop where
  positive : 0 < j
  returns : ∀ z, π j z = π 0 (u z)
  agrees : ∀ l < j, ∀ z p, g (π l z) = some p → p = π (l + 1) z

namespace ProjectionData

variable {g : X → Option X} {u : Y → Y} {π : ℕ → Y → X} {j : ℕ}

/-- Pull the closed graph back along consecutive projections. Its equations
hold on a dense set, hence everywhere. A legal input has a singleton fiber. -/
theorem of_dense_graph [TopologicalSpace Y]
    (positive : 0 < j) (returns : ∀ z, π j z = π 0 (u z))
    (graph : X → X → Prop)
    (fiber : ∀ a b, g a = some b → ∀ c, graph a c ↔ b = c)
    (pullback_closed : ∀ l < j, IsClosed {z | graph (π l z) (π (l + 1) z)})
    (D : Set Y) (dense : Dense D)
    (on_dense : ∀ l < j, ∀ z ∈ D, g (π l z) = some (π (l + 1) z)) :
    ProjectionData g u π j := by
  refine ⟨positive, returns, ?_⟩
  intro l hl z p hp
  have included : D ⊆ {w | graph (π l w) (π (l + 1) w)} := by
    intro w hw
    exact (fiber _ _ (on_dense l hl w hw) (π (l + 1) w)).2 rfl
  apply (fiber _ _ hp (π (l + 1) z)).1
  exact closure_minimal included (pullback_closed l hl) (dense z)

variable {x : ℕ → X} {Q : Y} {i : ℕ}

/-- Every lift above the current point projects correctly through a whole block,
including its final point. Legality is used only at the actual orbit points. -/
theorem project_within (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    {l : ℕ} (hl : l ≤ j) : x (i + l) = π l Q := by
  induction l with
  | zero => exact hQ.symm
  | succ l ih =>
    have hlt : l < j := hl
    exact projection.agrees l hlt Q _
      ((congrArg g (ih hlt.le).symm).trans (hx (i + l)))

/-- Iterating the return on the normalization gives all the residue orbits. -/
theorem project (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    (n : ℕ) {l : ℕ} (hl : l ≤ j) : x (i + j * n + l) = π l ((u^[n]) Q) := by
  have origin : π 0 ((u^[n]) Q) = x (i + j * n) := by
    induction n with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact hQ
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.mul_succ, ← Nat.add_assoc]
      exact (projection.returns ((u^[n]) Q)).symm.trans
        (projection.project_within hx ih (Nat.le_refl j)).symm
  exact projection.project_within hx origin hl

/-- Two branches above a singular starting point give the same surface points. -/
theorem branch_independent (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) {R : Y}
    (hQ : π 0 Q = x i) (hR : π 0 R = x i)
    (n : ℕ) {l : ℕ} (hl : l ≤ j) : π l ((u^[n]) Q) = π l ((u^[n]) R) :=
  (projection.project hx hQ n hl).symm.trans (projection.project hx hR n hl)

theorem hit_iff (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    (n : ℕ) {l : ℕ} (hl : l ≤ j) (V : Set X) :
    x (i + j * n + l) ∈ V ↔ (u^[n]) Q ∈ π l ⁻¹' V := by
  simp only [projection.project hx hQ n hl, Set.mem_preimage]

/-- On an irreducible curve the geometric input is finiteness of each proper
closed subset. The full pullback gives an entire progression of hits. -/
theorem all_or_finite [TopologicalSpace Y] (projection : ProjectionData g u π j)
    (hx : ∀ m, g (x m) = some (x (m + 1))) (hQ : π 0 Q = x i)
    {l : ℕ} (hl : l ≤ j) (V : Set X)
    (proper_finite : ∀ T : Set Y, IsClosed T → T ≠ Set.univ → T.Finite)
    (pullback_closed : IsClosed (π l ⁻¹' V)) :
    (∀ n : ℕ, x (i + j * n + l) ∈ V) ∨
      ∃ T : Set Y, T.Finite ∧ ∀ n : ℕ, x (i + j * n + l) ∈ V ↔ (u^[n]) Q ∈ T := by
  by_cases hall : π l ⁻¹' V = Set.univ
  · left
    intro n
    apply (projection.hit_iff hx hQ n hl V).2
    simp only [hall, Set.mem_univ]
  · exact Or.inr ⟨π l ⁻¹' V, proper_finite _ pullback_closed hall,
      fun n => projection.hit_iff hx hQ n hl V⟩

end ProjectionData

end Q476.CurveLift
