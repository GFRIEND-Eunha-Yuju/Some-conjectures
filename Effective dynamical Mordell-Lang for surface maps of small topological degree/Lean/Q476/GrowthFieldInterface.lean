import Q476.AlgoVectorBounds
import Q476.GrowthFieldCoeff
import Q476.GrowthRationalData
import Q476.AlgoProjective

/-! Build a projective input and coefficient bounds from computed field data. -/
namespace Q476.Growth

open Algo

structure FieldProjective (K : Type*) [Field K] [NumberField K] (d : ℕ) where
  codes : FieldData K
  P : NormalPoint K d
  charts : List (Fin d → PolyExpr (Fin d) K)
  homogeneous : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n
  target : List (PolyExpr (Fin d) K)
  projected : List (List (PolyExpr (Fin d) K))
  b : ℕ
  degree : ℕ
  tripleCoeff : ℕ
  pairCoeff : ℕ
  hb : 1 ≤ b
  triplePos : 0 < tripleCoeff
  pairPos : 0 < pairCoeff

namespace FieldProjective

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {d : ℕ}

def input (a : FieldProjective K d) : ProjectiveInput K d :=
  a.codes.input a.P a.charts a.homogeneous a.target a.projected
    a.b a.degree a.tripleCoeff a.pairCoeff a.hb a.triplePos a.pairPos

end FieldProjective
end Q476.Growth

namespace Q476.Algo.VectorCert

open NumberField Growth

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K] {n d : ℕ}
variable (codes : FieldData K)

def fieldEntryBound (p : PolyExpr (Vars n d) K) : ℕ :=
  ∑ a ∈ p.support, codes.coeffBound [p.coeff a]

theorem fieldEntryBound_le (p : PolyExpr (Vars n d) K) (v : InfinitePlace K) :
    (∑ a ∈ p.toMv.support, v (p.toMv.coeff a)) ≤ (fieldEntryBound codes p : ℝ) := by
  simp only [fieldEntryBound, Nat.cast_sum, PolyExpr.support_eq, PolyExpr.coeff_eq]
  exact Finset.sum_le_sum fun a _ =>
    codes.le_coeffBound [p.toMv.coeff a] (by simp) v

def fieldBound : List (Form K n d) → ℕ
  | [] => 1
  | p :: ps => (∑ j, fieldEntryBound codes (p j)) + fieldBound ps

theorem fieldBound_pos (ps : List (Form K n d)) : 0 < fieldBound codes ps := by
  induction ps with
  | nil => simp [fieldBound]
  | cons p ps ih => rw [fieldBound]; omega

theorem fieldEntry_le_bound (ps : List (Form K n d)) (p : Form K n d) (hp : p ∈ ps) (j : Fin d) :
    fieldEntryBound codes (p j) ≤ fieldBound codes ps := by
  induction ps with
  | nil => simp at hp
  | cons q ps ih =>
    rw [fieldBound]
    rcases List.mem_cons.mp hp with rfl | hp
    · apply le_trans _ (Nat.le_add_right _ _)
      exact Finset.single_le_sum (f := fun i => fieldEntryBound codes (p i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    · exact (ih hp).trans (Nat.le_add_left _ _)

theorem fieldTest_valid (t : RationalTable K) (ps : List (Form K n d)) (c : Fin n → ℕ) (m : ℕ)
    (h : test t ps c m = true) : Valid ps c m (fieldBound codes ps : ℝ) := by
  intro p hp j
  obtain ⟨hd, hi⟩ := (test_iff t ps c m).mp h p hp j
  refine ⟨hd, hi, fun v => (fieldEntryBound_le codes (p j) v).trans ?_⟩
  exact_mod_cast fieldEntry_le_bound codes ps p hp j

end Q476.Algo.VectorCert
