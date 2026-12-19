import PMEval42
import PMGodement42

/-! # Bounded representatives of Godement cycles on nested charts -/

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Positive.Godement42

set_option autoImplicit false

namespace Positive.Nested42.Atlas

variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
  [CompactSpace X] (A : Atlas M)

/-- Take primitives one level out. Their differences are regular there, so on the
smaller pairwise overlaps they admit bounded coordinates in the first chart's frame. -/
theorem representatives (n : ℕ) (z : M.ab.D1) (hz : M.ab.δ1 z = 0) :
    ∃ (f : A.C1 n) (t : Fin A.size → M.Raw),
      (∀ i, ∀ x ∈ A.U n i, M.ab.δ0 (t i) x = z x) ∧
      (∀ i j x, x ∈ A.U n i → x ∈ A.U n j → t i x - t j x = A.read1 n f i j x) := by
  choose t ht using fun i : Fin A.size ↦
    primitive_on (M := M) hz (A.U (n + 1) i) (A.acyclic (n + 1) i 1 zero_lt_one)
  have reg (i j : Fin A.size) : ∀ x ∈ A.face (n + 1) i j, M.RegAt x (t i - t j) := by
    intro x hx
    apply (regular_iff M _ x).mpr
    rw [map_sub, Pi.sub_apply, ht i x hx.1, ht j x hx.2, sub_self]
  choose f hf using fun i j : Fin A.size ↦
    (A.patch i).read_lift (V := A.face (n + 1) i j) (U := A.face n i j)
      (A.pair (Nat.lt_succ_self n) i j) (fun _ hx ↦ A.sub (n + 1) i hx.1)
      (t i - t j) (reg i j)
  exact ⟨f, t, fun i x hx ↦ ht i x (A.mono (Nat.le_succ n) i hx),
    fun i j x hi hj ↦ (hf i j x ⟨hi, hj⟩).symm⟩

end Positive.Nested42.Atlas
