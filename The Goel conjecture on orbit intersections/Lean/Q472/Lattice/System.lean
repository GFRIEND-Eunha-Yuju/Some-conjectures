import Q472.Lattice.Restrict

/-!
Solve a finite list of integer affine equations and congruences. Modulus
zero denotes an equation. One equation with nonzero coefficient row is
required for the output to be representable by at most one integer line.
-/

namespace Q472.Lattice

def impose (out : Option Line) (w : Constraint) : Option Line :=
  out.bind (fun s => restrict s w)

theorem impose_iff (out : Option Line) (w : Constraint) (x y : ℤ) :
    Represents (impose out w) x y ↔ Represents out x y ∧ w.Holds x y := by
  cases out with
  | none => simp [impose]
  | some s =>
    rw [represents_some]
    exact restrict_iff s w x y

private theorem all_cons (w : Constraint) (ws : List Constraint) (x y : ℤ) :
    (∀ z ∈ w :: ws, z.Holds x y) ↔ w.Holds x y ∧ ∀ z ∈ ws, z.Holds x y := by
  constructor
  · intro h
    exact ⟨h w (by simp), fun z hz => h z (List.mem_cons_of_mem _ hz)⟩
  · rintro ⟨hw, hws⟩ z hz
    rcases List.mem_cons.mp hz with rfl | hm
    · exact hw
    · exact hws z hm

/-- Process the rows after the first nontrivial equation. -/
def narrow : Option Line → List Constraint → Option Line
  | out, [] => out
  | out, w :: ws => narrow (impose out w) ws

theorem narrow_iff (out : Option Line) (ws : List Constraint) (x y : ℤ) :
    Represents (narrow out ws) x y ↔
      Represents out x y ∧ ∀ w ∈ ws, w.Holds x y := by
  induction ws generalizing out with
  | nil => simp [narrow]
  | cons w ws ih =>
    rw [narrow, ih, impose_iff, all_cons, and_assoc]

/-- Rows before the first nontrivial equation are imposed on the way back.
Each input row is used exactly once. -/
def solve : List Constraint → Option Line
  | [] => none
  | w :: ws =>
    if w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0) then
      narrow (Binary.solve w.a w.b w.c) ws
    else impose (solve ws) w

theorem solve_iff (ws : List Constraint) (x y : ℤ)
    (h : ∃ w ∈ ws, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0)) :
    Represents (solve ws) x y ↔ ∀ w ∈ ws, w.Holds x y := by
  induction ws with
  | nil => simp at h
  | cons w ws ih =>
    rw [all_cons]
    by_cases hw : w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0)
    · rw [solve, if_pos hw, narrow_iff, Binary.solve_iff _ _ _ _ _ hw.2]
      have he : w.Holds x y ↔ w.a * x + w.b * y = w.c := by
        simp [Constraint.Holds, hw.1, sub_eq_zero]
      rw [he]
    · have ht : ∃ z ∈ ws, z.modulus = 0 ∧ (z.a ≠ 0 ∨ z.b ≠ 0) := by
        obtain ⟨z, hz, he⟩ := h
        rcases List.mem_cons.mp hz with hzw | hm
        · subst z
          exact (hw he).elim
        · exact ⟨z, hm, he⟩
      rw [solve, if_neg hw, impose_iff, ih ht, and_comm]

theorem solve_none_iff (ws : List Constraint)
    (h : ∃ w ∈ ws, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0)) :
    solve ws = none ↔ ¬ ∃ x y : ℤ, ∀ w ∈ ws, w.Holds x y := by
  constructor
  · rintro hs ⟨x, y, hxy⟩
    have hr := (solve_iff ws x y h).mpr hxy
    rw [hs] at hr
    exact represents_none x y hr
  · intro hn
    cases hs : solve ws with
    | none => rfl
    | some s =>
      exact (hn ⟨s.x 0, s.y 0,
        (solve_iff ws _ _ h).mp ⟨s, hs, 0, rfl, rfl⟩⟩).elim

end Q472.Lattice
