import Q472.Lattice.System
import Q472.Decision.Solver

/-!
Convert the integer equations for one matching to zero or one search line.
The residual compiler supplies integer coefficient lists after substituting
the computed affine parameterization. Its only obligation is a pointwise
polynomial identity on the line returned by the integer solver.
-/
namespace Q472.Lattice.Decision

open Q472.Decision

def attach (s : Line) (equations : List (List ℤ)) : Solver.Line :=
  ⟨s.a, s.b, s.c, s.d, equations⟩

def compile (ws : List Constraint) (residual : Line → List (List ℤ)) :
    List Solver.Line :=
  match solve ws with
  | none => []
  | some s => [attach s (residual s)]

theorem mem_compile (ws : List Constraint) (residual : Line → List (List ℤ))
    (l : Solver.Line) :
    l ∈ compile ws residual ↔ ∃ s, solve ws = some s ∧ l = attach s (residual s) := by
  cases hs : solve ws <;> simp [compile, hs]

theorem compile_iff (ws : List Constraint) (residual : Line → List (List ℤ))
    (P : ℤ → ℤ → Prop)
    (h : ∃ w ∈ ws, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0))
    (hs : ∀ s, solve ws = some s → ∀ t,
      (∀ p ∈ residual s, Solver.horner p t = 0) ↔ P (s.x t) (s.y t))
    (x y : ℤ) :
    (∃ l ∈ compile ws residual, ∃ t : ℤ, l.a + l.b * t = x ∧ l.c + l.d * t = y ∧
      ∀ p ∈ l.equations, Solver.horner p t = 0) ↔
      (∀ w ∈ ws, w.Holds x y) ∧ P x y := by
  constructor
  · rintro ⟨l, hl, t, hx, hy, hp⟩
    obtain ⟨s, he, rfl⟩ := (mem_compile ws residual l).mp hl
    change s.x t = x at hx
    change s.y t = y at hy
    refine ⟨(solve_iff ws x y h).mp ⟨s, he, t, hx, hy⟩, ?_⟩
    rw [← hx, ← hy]
    exact (hs s he t).mp hp
  · rintro ⟨hw, hp⟩
    obtain ⟨s, he, t, hx, hy⟩ := (solve_iff ws x y h).mpr hw
    refine ⟨attach s (residual s), (mem_compile ws residual _).mpr ⟨s, he, rfl⟩,
      t, hx, hy, (hs s he t).mpr ?_⟩
    rw [hx, hy]
    exact hp

def check (ws : List Constraint) (residual : Line → List (List ℤ)) : Bool :=
  (compile ws residual).any Solver.Line.solve

theorem check_iff (ws : List Constraint) (residual : Line → List (List ℤ))
    (P : ℤ → ℤ → Prop)
    (h : ∃ w ∈ ws, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0))
    (hs : ∀ s, solve ws = some s → ∀ t,
      (∀ p ∈ residual s, Solver.horner p t = 0) ↔ P (s.x t) (s.y t)) :
    check ws residual = true ↔ ∃ n m : ℕ, (∀ w ∈ ws, w.Holds n m) ∧ P n m := by
  rw [check, List.any_eq_true]
  constructor
  · rintro ⟨l, hl, hsol⟩
    obtain ⟨t, hx, hy, hp⟩ := l.solve_iff.mp hsol
    refine ⟨(l.a + l.b * t).toNat, (l.c + l.d * t).toNat,
      (compile_iff ws residual P h hs _ _).mp ?_⟩
    exact ⟨l, hl, t, (Int.toNat_of_nonneg hx).symm, (Int.toNat_of_nonneg hy).symm, hp⟩
  · rintro ⟨n, m, hn⟩
    obtain ⟨l, hl, t, hx, hy, hp⟩ := (compile_iff ws residual P h hs n m).mpr hn
    exact ⟨l, hl, l.solve_iff.mpr ⟨t, by omega, by omega, hp⟩⟩

end Q472.Lattice.Decision
