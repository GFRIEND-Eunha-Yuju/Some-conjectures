import TestMovingEstimate55Block

/-! Dominate two generated blocks by powers of one line, keeping the exact
integer homogeneity factor even when some exponents are zero. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {D k n t : ℕ} {A B P U : X.Line}
variable [IsIntegral X] [IsProjective π] [Smooth π]

/-- Scaling an entire block leaves the other entries unchanged. -/
theorem cutInt_replicate_pow (hp : Numerical.Pure π D) (m : ℕ) (xs : List X.Line)
    (hl : m+xs.length = D) (U : X.Line) (k : ℕ) :
    cutInt π (List.replicate m (U^k) ++ xs) =
      (k:ℤ)^m * cutInt π (List.replicate m U ++ xs) := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    have hp' : Numerical.Pure π (m+xs.length+1) := by rwa [show m+xs.length+1 = D by omega]
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
      cutInt_pow hp' (by simp),cutInt_front_block hp hl (U^k) U,
      ih (U::xs) (by rw [List.length_cons]; omega),
      cutInt_front_block hp hl U U,pow_succ',mul_assoc]

/-- Two independent effective upper bounds yield a top self-intersection cap. -/
theorem cutInt_two_blocks_le (hp : Numerical.Pure π D) (m l : ℕ) (hl : m+l = D)
    (hA : A.GloballyGenerated) (hP : P.GloballyGenerated) (hU : U.GloballyGenerated)
    (ha : Eff (U^k/A)) (hp' : Eff (U/P)) :
    cutInt π (List.replicate m A ++ List.replicate l P) ≤
      (k:ℤ)^m * selfCut π D U := by
  have hg {L : X.Line} (h : L.GloballyGenerated) (b : ℕ) :
      ∀ N ∈ List.replicate b L, N.GloballyGenerated := by
    intro N hN
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hN
    exact h
  have h₁ : m+(List.replicate l P).length = D := by simpa using hl
  refine (cutInt_replicate_mono_of_eff hp _ _ h₁ (hg hP l) (hU.pow k) hA ha).trans ?_
  rw [cutInt_replicate_pow hp _ _ h₁]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (Int.natCast_nonneg k) m)
  have h₂ := cutInt_replicate_mono_of_eff hp l (List.replicate m U) (by simp; omega)
    (hg hU m) hU hP hp'
  rw [← List.replicate_add,show l+m = D by omega] at h₂
  rw [cutInt_perm hp (by simp; omega) List.perm_append_comm]
  exact h₂

/-- The envelope for the perturbed line uses only the two original bounds. -/
theorem perturb_eff_bound (hBnd : Eff (U^(n*t)/B)) (hPnd : Eff (U/P)) :
    Eff (U^((n+1)*t)/(B*P^t)) := by
  have h := hBnd.mul (hPnd.pow t)
  rw [div_pow,div_mul_div_comm,← pow_add] at h
  rwa [Nat.add_mul,one_mul]

#print axioms cutInt_replicate_pow
#print axioms cutInt_two_blocks_le
#print axioms perturb_eff_bound
end Positive.Active.Deng.Higher52
end
