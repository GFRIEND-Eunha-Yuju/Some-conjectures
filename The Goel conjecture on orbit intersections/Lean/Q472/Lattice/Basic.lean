import Mathlib

/-! Integer lines for the two orbit indices. A zero stride can restrict
the common parameter to a single integer. No positivity is imposed here. -/

namespace Q472.Lattice

structure Line where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

namespace Line

def x (s : Line) (t : ℤ) : ℤ := s.a + s.b * t

def y (s : Line) (t : ℤ) : ℤ := s.c + s.d * t

def onLine (s : Line) (x y : ℤ) : Prop :=
  ∃ t : ℤ, s.x t = x ∧ s.y t = y

def reparam (s : Line) (offset stride : ℤ) : Line where
  a := s.x offset
  b := s.b * stride
  c := s.y offset
  d := s.d * stride

@[simp] theorem x_reparam (s : Line) (offset stride k : ℤ) :
    (s.reparam offset stride).x k = s.x (offset + stride * k) := by
  simp only [reparam, x, mul_add, mul_assoc, add_assoc]

@[simp] theorem y_reparam (s : Line) (offset stride k : ℤ) :
    (s.reparam offset stride).y k = s.y (offset + stride * k) := by
  simp only [reparam, y, mul_add, mul_assoc, add_assoc]

theorem onLine_reparam (s : Line) (offset stride x y : ℤ) :
    (s.reparam offset stride).onLine x y ↔
      ∃ t : ℤ, (∃ k : ℤ, t = offset + stride * k) ∧ s.x t = x ∧ s.y t = y := by
  constructor
  · rintro ⟨k, hx, hy⟩
    rw [x_reparam] at hx
    rw [y_reparam] at hy
    exact ⟨offset + stride * k, ⟨k, rfl⟩, hx, hy⟩
  · rintro ⟨t, ⟨k, rfl⟩, hx, hy⟩
    exact ⟨k, (x_reparam s offset stride k).trans hx,
      (y_reparam s offset stride k).trans hy⟩

end Line

/-- The empty output has no integer points. -/
def Represents (out : Option Line) (x y : ℤ) : Prop :=
  ∃ s, out = some s ∧ s.onLine x y

@[simp] theorem represents_some (s : Line) (x y : ℤ) :
    Represents (some s) x y ↔ s.onLine x y := by
  simp [Represents]

@[simp] theorem represents_none (x y : ℤ) : ¬ Represents none x y := by
  simp [Represents]

end Q472.Lattice
