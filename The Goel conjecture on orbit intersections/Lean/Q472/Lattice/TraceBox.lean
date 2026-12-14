import Mathlib

/-!
The trace bound supplies an integer box and a decoding map. Enumerate the box
one coordinate at a time, including the unique vector in dimension zero.
-/

namespace Q472.Lattice.TraceBox

private def entries (B : ℕ) : List ℤ :=
  (List.range (2 * B + 1)).map (fun j : ℕ => (j : ℤ) - (B : ℤ))

private theorem mem_entries (B : ℕ) (a : ℤ) (ha : a.natAbs ≤ B) :
    a ∈ entries B := by
  unfold entries
  rw [List.mem_map]
  refine ⟨(a + (B : ℤ)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private def vectors (B : ℕ) : (d : ℕ) → List (Fin d → ℤ)
  | 0 => [fun _ => 0]
  | d + 1 => (entries B).flatMap fun a =>
      (vectors B d).map fun v => Fin.cons (α := fun _ => ℤ) a v

private theorem mem_vectors (B : ℕ) {d : ℕ} (z : Fin d → ℤ)
    (hz : ∀ i, (z i).natAbs ≤ B) : z ∈ vectors B d := by
  induction d with
  | zero =>
    rw [vectors]
    apply List.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    rw [vectors]
    refine List.mem_flatMap.mpr ⟨z 0, mem_entries B (z 0) (hz 0), ?_⟩
    refine List.mem_map.mpr ⟨fun j : Fin d => z j.succ, ih _ (fun j => hz j.succ), ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp

variable {K : Type*} [Field K] [DecidableEq K] {d : ℕ}

private def unitOrOne (x : K) : Kˣ :=
  if h : x = 0 then 1 else Units.mk0 x h

/-- A zero decode contributes the harmless extra candidate 1. -/
def candidates (B : ℕ) (decode : (Fin d → ℤ) → K) : List Kˣ :=
  (vectors B d).map fun z => unitOrOne (decode z)

theorem mem_candidates (B : ℕ) (decode : (Fin d → ℤ) → K) (y : Kˣ)
    (z : Fin d → ℤ) (hz : ∀ i, (z i).natAbs ≤ B) (he : decode z = (y : K)) :
    y ∈ candidates B decode := by
  refine List.mem_map.mpr ⟨z, mem_vectors B z hz, ?_⟩
  simp only [he, unitOrOne, dif_neg (Units.ne_zero y)]
  apply Units.ext
  rfl

end Q472.Lattice.TraceBox
