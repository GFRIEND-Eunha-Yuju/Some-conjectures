import Q472.Lattice.Binary

/-!
Section 4. After restricting the two indices to an integer line, a further
linear constraint on its parameter is a divisibility condition. Modulus zero
encodes equality. The returned offset and stride can be passed to Line.reparam.
-/

namespace Q472.Lattice.Unary

private theorem project_iff (out : Option Line) (t : ℤ) :
    (∃ p : ℤ × ℤ, out.map (fun s => (s.a, s.b)) = some p ∧
      ∃ k : ℤ, t = p.1 + p.2 * k) ↔ ∃ y : ℤ, Represents out t y := by
  cases out with
  | none => simp
  | some s =>
    constructor
    · rintro ⟨p, hp, k, ht⟩
      change some (s.a, s.b) = some p at hp
      have he : (s.a, s.b) = p := Option.some.inj hp
      subst p
      exact ⟨s.y k, s, rfl, k, ht.symm, rfl⟩
    · rintro ⟨y, hy⟩
      obtain ⟨k, hx, _⟩ := (represents_some s t y).mp hy
      exact ⟨(s.a, s.b), rfl, k, hx.symm⟩

/-- All solutions of a linear congruence, including the case of zero modulus. -/
def solve (a c m : ℤ) : Option (ℤ × ℤ) :=
  if a = 0 ∧ m = 0 then
    if c = 0 then some (0, 1) else none
  else
    (Binary.solve a (-m) c).map (fun s => (s.a, s.b))

theorem solve_iff (a c m t : ℤ) :
    (∃ p : ℤ × ℤ, solve a c m = some p ∧ ∃ k : ℤ, t = p.1 + p.2 * k) ↔
      m ∣ a * t - c := by
  by_cases h : a = 0 ∧ m = 0
  · rcases h with ⟨rfl, rfl⟩
    by_cases hc : c = 0
    · subst c
      exact iff_of_true ⟨(0, 1), by simp [solve], t, by simp⟩ (by simp)
    · simp [solve, hc]
  · have hn : a ≠ 0 ∨ -m ≠ 0 := by omega
    rw [solve, if_neg h, project_iff]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨y, ?_⟩
      have he := (Binary.solve_iff a (-m) c t y hn).mp hy
      linarith only [he]
    · rintro ⟨y, hy⟩
      refine ⟨y, (Binary.solve_iff a (-m) c t y hn).mpr ?_⟩
      linarith only [hy]

end Q472.Lattice.Unary
