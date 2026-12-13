import ExExamples
import ExRoots
import ExUnique

/-!
Counterexamples to the two assertions in Gautschi and Zhang, Conjecture 3.5.
The normalized symmetric Jacobi measure at α = β = 0 is dx/2.
Both assertions would hold on this subfamily if the conjecture held.
-/

open Polynomial
namespace Q411

def PositiveOuter (p : ℝ[X]) (x : ℝ) : Prop :=
  1 ≤ x ∧ p.eval x = 0

theorem no_outer :
    ∃! p : ℝ[X], Orth 0 (1/60) 3 p ∧ ∀ x : ℝ, p.eval x = 0 → |x| < 1 := by
  refine ⟨cubic (9/11), ⟨cubic_orth, ?_⟩, ?_⟩
  · intro x hx
    rw [eval_cubic] at hx
    exact cubic_inside hx
  · intro q hq
    exact hq.1.unique cubic_orth (by norm_num) (by norm_num) (by norm_num)

theorem outer_reversal :
    ∃ p q : ℝ[X], Orth 2 (1/20) 4 p ∧ Orth 2 (1/20) 5 q ∧
    (∃! x, PositiveOuter p x) ∧ (∃! y, PositiveOuter q y) ∧
    ∀ x y, PositiveOuter p x → PositiveOuter q y → x < y := by
  refine ⟨quartic, quintic, quartic_orth, quintic_orth, ?_, ?_, ?_⟩
  · simpa only [PositiveOuter, eval_quartic] using quartic_outer
  · simpa only [PositiveOuter, eval_quintic] using quintic_outer
  · rintro x y ⟨hx, fx⟩ ⟨hy, fy⟩
    rw [eval_quartic] at fx
    rw [eval_quintic] at fy
    exact outer_lt hx hy fx fy

/-- Even the existence of one zero outside the open interval fails. -/
def OutsideAssertion : Prop :=
  ∀ g h : ℝ, 0 ≤ g → 0 < h → ∀ n : ℕ, 3 ≤ n →
    ∀ p : ℝ[X], Orth g h n p → ∃ x : ℝ, p.eval x = 0 ∧ 1 ≤ |x|

/-- The proposed direction of motion at consecutive degrees, restricted
to cases in which the positive outer zeros are uniquely determined. -/
def MonotonicityAssertion : Prop :=
  ∀ g h : ℝ, 0 ≤ g → 0 < h → ∀ n : ℕ, 4 ≤ n →
    ∀ p q : ℝ[X], Orth g h n p → Orth g h (n+1) q →
      (∃! x, PositiveOuter p x) → (∃! y, PositiveOuter q y) →
      ∀ x y, PositiveOuter p x → PositiveOuter q y → y ≤ x

theorem gautschi_zhang : (¬ OutsideAssertion) ∧ (¬ MonotonicityAssertion) := by
  constructor
  · intro h
    obtain ⟨p, ⟨hp, hi⟩, _⟩ := no_outer
    obtain ⟨x, hx, hle⟩ := h 0 (1/60) (by norm_num) (by norm_num) 3 le_rfl p hp
    exact (hi x hx).not_ge hle
  · intro h
    obtain ⟨p,q,hp,hq,hu,hv,hlt⟩ := outer_reversal
    obtain ⟨x,hx⟩ := hu.exists
    obtain ⟨y,hy⟩ := hv.exists
    exact (hlt x y hx hy).not_ge
      (h 2 (1/20) (by norm_num) (by norm_num) 4 le_rfl p q hp hq hu hv x y hx hy)

#print axioms gautschi_zhang
#print axioms second_cubic_orth
#print axioms Orth.unique
#print axioms quartic_roots
#print axioms quintic_roots

#print axioms cubic_roots
#print axioms second_cubic_roots
#print axioms second_cubic_gt
#print axioms cubic_formula
#print axioms unnormalized_identity
#print axioms sob_X_pow
#print axioms sob_pos

end Q411
