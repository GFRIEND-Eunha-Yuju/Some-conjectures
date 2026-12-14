import Q472.Lattice.Unary

/-!
Restrict an integer line to one further congruence. Modulus zero
expresses an equality. Both a constant line and a singleton output
use the same parameterization as an infinite progression.
-/

namespace Q472.Lattice

structure Constraint where
  a : ℤ
  b : ℤ
  c : ℤ
  modulus : ℤ

def Constraint.Holds (w : Constraint) (x y : ℤ) : Prop :=
  w.modulus ∣ w.a * x + w.b * y - w.c

def restrict (s : Line) (w : Constraint) : Option Line :=
  (Unary.solve (w.a * s.b + w.b * s.d)
    (w.c - w.a * s.a - w.b * s.c) w.modulus).map
      (fun p => s.reparam p.1 p.2)

private theorem represents_reparam_map_iff
    (s : Line) (out : Option (ℤ × ℤ)) (x y : ℤ) :
    Represents (out.map (fun p => s.reparam p.1 p.2)) x y ↔
      ∃ t : ℤ, (∃ p : ℤ × ℤ, out = some p ∧ ∃ k : ℤ, t = p.1 + p.2 * k) ∧
        s.x t = x ∧ s.y t = y := by
  cases out with
  | none => simp [Represents]
  | some p => simp [Represents, Line.onLine_reparam]

private theorem constraint_substitute (s : Line) (w : Constraint) (t : ℤ) :
    w.modulus ∣ (w.a * s.b + w.b * s.d) * t - (w.c - w.a * s.a - w.b * s.c) ↔
      w.Holds (s.x t) (s.y t) := by
  unfold Constraint.Holds Line.x Line.y
  rw [show (w.a * s.b + w.b * s.d) * t - (w.c - w.a * s.a - w.b * s.c) =
      w.a * (s.a + s.b * t) + w.b * (s.c + s.d * t) - w.c by ring]

theorem restrict_iff (s : Line) (w : Constraint) (x y : ℤ) :
    Represents (restrict s w) x y ↔ s.onLine x y ∧ w.Holds x y := by
  unfold restrict
  rw [represents_reparam_map_iff]
  simp only [Unary.solve_iff, constraint_substitute]
  constructor
  · rintro ⟨t, hw, rfl, rfl⟩
    exact ⟨⟨t, rfl, rfl⟩, hw⟩
  · rintro ⟨⟨t, rfl, rfl⟩, hw⟩
    exact ⟨t, hw, rfl, rfl⟩

end Q472.Lattice
