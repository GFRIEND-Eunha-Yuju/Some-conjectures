import TestHigher52MonoCut
import Mathlib.Tactic.Linarith

/-! Finite increments of a block of equal entries in a top mixed intersection.
The bounds use the two endpoints; no positivity of a derivative is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D : ℕ} {B P : X.Line}
variable [IsIntegral X] [IsProjective π] [Smooth π]

theorem cutInt_front_block (hp : Numerical.Pure π D) {m : ℕ} {xs : List X.Line}
    (hl : m+1+xs.length = D) (A L : X.Line) :
    cutInt π (L :: (List.replicate m A ++ xs)) =
      cutInt π (List.replicate m A ++ L::xs) := by
  exact cutInt_perm hp (by simp; omega) (perm_front L (List.replicate m A) xs)

private theorem cutInt_add_slot (hp : Numerical.Pure π D) {m : ℕ} {xs : List X.Line}
    (hl : m+1+xs.length = D) (A B P : X.Line) (t : ℕ) :
    cutInt π (List.replicate m A ++ (B*P^t)::xs) =
      cutInt π (List.replicate m A ++ B::xs) +
        (t:ℤ)*cutInt π (P::(List.replicate m A ++ xs)) := by
  have hp' : Numerical.Pure π (m+xs.length+1) := by rwa [show m+xs.length+1 = D by omega]
  rw [← cutInt_front_block hp hl,← cutInt_front_block hp hl,
    cutInt_mul hp' (by simp),cutInt_pow hp' (by simp)]

private theorem block_snoc {α : Type*} (m : ℕ) (a : α) (xs : List α) :
    List.replicate m a ++ a::xs = List.replicate (m+1) a ++ xs := by
  rw [List.replicate_succ',List.append_assoc,List.singleton_append]

/-- Integral two-sided first variation of an arbitrary block. Each of the `m+1`
slots contributes `t` times a mixed intersection between the endpoint values. -/
theorem cutInt_block_bounds (hp : Numerical.Pure π D) (hB : B.GloballyGenerated)
    (hP : P.GloballyGenerated) (t m : ℕ) (xs : List X.Line) (hl : m+1+xs.length = D)
    (hx : ∀ L ∈ xs, L.GloballyGenerated) :
    let A := B*P^t
    let δ := cutInt π (List.replicate (m+1) A ++ xs) - cutInt π (List.replicate (m+1) B ++ xs)
    (m+1:ℤ)*t*cutInt π (P::(List.replicate m B ++ xs)) ≤ δ ∧
    δ ≤ (m+1:ℤ)*t*cutInt π (P::(List.replicate m A ++ xs)) := by
  let A := B*P^t
  have hA : A.GloballyGenerated := hB.mul (hP.pow _)
  have hAB : Eff (A/B) := by rw [show A = B*P^t from rfl,mul_div_cancel_left]; exact (hP.pow _).eff
  induction m generalizing xs with
  | zero =>
    have hp' : Numerical.Pure π (xs.length+1) := by rwa [show xs.length+1 = D by omega]
    simp only [List.replicate_zero,List.replicate_succ,List.cons_append,List.nil_append,
      cutInt_mul hp' (rfl : xs.length = xs.length),cutInt_pow hp' (rfl : xs.length = xs.length),
      Nat.cast_zero,zero_add,one_mul,add_sub_cancel_left,le_refl,and_self]
  | succ m ih =>
    have htail (L : X.Line) (hL : L.GloballyGenerated) : ∀ N ∈ L::xs, N.GloballyGenerated := by
      intro N hN
      rcases List.mem_cons.mp hN with rfl|h
      · exact hL
      · exact hx N h
    have hlo := (ih (B::xs) (by rw [List.length_cons]; omega) (htail B hB)).1
    have hhi := (ih (A::xs) (by rw [List.length_cons]; omega) (htail A hA)).2
    have hcomp := cutInt_replicate_mono_of_eff hp (m+1) (P::xs)
      (by rw [List.length_cons]; omega) (htail P hP) hA hB hAB
    rw [← cutInt_front_block hp hl,← cutInt_front_block hp hl] at hcomp
    have ht := mul_le_mul_of_nonneg_left hcomp (Int.natCast_nonneg t)
    have h₁ := cutInt_add_slot hp hl A B P t
    have h₂ := cutInt_add_slot hp hl B B P t
    dsimp only [A] at hlo hhi ht h₁ h₂ ⊢
    rw [block_snoc m B,block_snoc (m+1) B] at hlo
    rw [block_snoc m (B*P^t),block_snoc (m+1) (B*P^t)] at hhi
    rw [block_snoc (m+1) (B*P^t)] at h₁
    rw [block_snoc (m+1) B] at h₂
    rw [Nat.cast_succ]
    constructor
    · linarith only [h₁,hlo,ht]
    · linarith only [h₂,hhi,ht]

#print axioms cutInt_block_bounds
end Positive.Active.Deng.Higher52
end
