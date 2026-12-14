import Q472.Lattice.Free
import Q472.Lattice.System

/-! Expand relations between powers into simultaneous integer equations
in the two orbit indices. These equations test the free coordinates. -/

namespace Q472.Lattice

structure Row (s : ℕ) where
  a : Fin s → ℤ
  b : Fin s → ℤ
  c : Fin s → ℤ

variable {s : ℕ}

def Row.eval (w : Row s) (x y : ℤ) : Fin s → ℤ :=
  x • w.a + y • w.b - w.c

variable {G : Type*} [AddCommGroup G] {f : (Fin s → ℤ) →+ G}

private def coordinateEquation (F : Free f) (w : Row s) (i : Fin F.rank) :
    Constraint where
  a := F.coord w.a i
  b := F.coord w.b i
  c := F.coord w.c i
  modulus := 0

def equations (F : Free f) (rows : List (Row s)) : List Constraint :=
  rows.flatMap fun w => (List.finRange F.rank).map (coordinateEquation F w)

private theorem coordinateEquation_mem (F : Free f) {rows : List (Row s)}
    {w : Row s} (hw : w ∈ rows) (i : Fin F.rank) :
    coordinateEquation F w i ∈ equations F rows := by
  unfold equations
  exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩

private theorem coordinateEquation_iff (F : Free f) (w : Row s) (i : Fin F.rank)
    (x y : ℤ) :
    (coordinateEquation F w i).Holds x y ↔ F.coord (w.eval x y) i = 0 := by
  unfold Row.eval
  rw [map_sub, map_add, map_zsmul, map_zsmul]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  simp [coordinateEquation, Constraint.Holds, zsmul_eq_mul, mul_comm]

theorem equations_iff (F : Free f) (rows : List (Row s)) (x y : ℤ) :
    (∀ w ∈ equations F rows, w.Holds x y) ↔
      ∀ w ∈ rows, F.coord (w.eval x y) = 0 := by
  constructor
  · intro h w hw
    funext i
    exact (coordinateEquation_iff F w i x y).mp (h _ (coordinateEquation_mem F hw i))
  · intro h u hu
    unfold equations at hu
    obtain ⟨w, hw, hi⟩ := List.mem_flatMap.mp hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hi
    apply (coordinateEquation_iff F w i x y).mpr
    exact congrFun (h w hw) i

theorem equations_nontrivial (F : Free f) (rows : List (Row s))
    (h : ∃ w ∈ rows, ∀ n : ℕ, 0 < n → n • f w.a ≠ 0) :
    ∃ w ∈ equations F rows, w.modulus = 0 ∧ (w.a ≠ 0 ∨ w.b ≠ 0) := by
  obtain ⟨w, hw, hinf⟩ := h
  have hcoord : ∃ i, F.coord w.a i ≠ 0 := by
    by_contra! hall
    apply hinf F.D F.pos
    exact (F.spec w.a).mp (funext hall)
  obtain ⟨i, hi⟩ := hcoord
  exact ⟨coordinateEquation F w i, coordinateEquation_mem F hw i, rfl, Or.inl hi⟩

end Q472.Lattice
