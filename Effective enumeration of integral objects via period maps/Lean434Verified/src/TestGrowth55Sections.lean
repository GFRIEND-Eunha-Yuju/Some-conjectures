import TestGrowth55Grid
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions

/-! Uniform correction for the complete linear series. The exponent r is
chosen once, independently of the line L and of the dilation k. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry Volume Module
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {X : Scheme.{0}} [IsIntegral X] {K : Type} [Field K] {d : ℕ}

/-- Clear the square-free monomials once, then peel off one layer of
exponents at a time. The denominator in degree k is exactly z^k. -/
theorem clearBox [CompactSpace X] [QuasiSeparatedSpace X]
    {A : X.Line} (ha : Big A) (p : Fin d → X.Fn) :
    ∃ r : ℕ, 0 < r ∧ ∃ z : X.Fn, z ≠ 0 ∧ ∀ k : ℕ, ∀ a : Fin d → ℕ, (∀ i, a i ≤ k) →
      ∃ t : X.Raw, ((A^r)^k).Reg t ∧ X.atGen t = (∏ i, p i ^ a i) * z^k := by
  let f (b : Fin d → Fin 2) := ∏ i, p i ^ (b i).val
  obtain ⟨r,hr,s,_,hz,hs⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ha.eventually_ratios 1 (Set.finite_range f))).exists
  simp only [mul_one] at hs
  refine ⟨r,hr,X.atGen s,hz,?_⟩
  intro k
  induction k with
  | zero =>
    intro a h
    have h0 : ∀ i, a i = 0 := fun i ↦ Nat.eq_zero_of_le_zero (h i)
    exact ⟨1,by rw [pow_zero]; exact reg_one _,by simp [h0]⟩
  | succ k ih =>
    intro a h
    let b : Fin d → Fin 2 := fun i ↦ ⟨min (a i) 1,by omega⟩
    obtain ⟨u,hu,eu⟩ := ih (fun i ↦ a i - 1) (fun i ↦ by specialize h i; omega)
    obtain ⟨w,hw,ew⟩ := hs _ ⟨b,rfl⟩
    rw [pow_succ]
    refine ⟨u*w,hu.mul hw,?_⟩
    rw [map_mul,eu,ew,mul_mul_mul_comm,pow_succ]
    unfold f
    rw [← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← pow_add,show a i - 1 + (b i).val = a i by dsimp [b]; omega]

/-- The full, lossless estimate. There is no factor depending on L
and the same r works for all powers k. -/
theorem growth_of_grid [CharZero K] (π : X ⟶ Sp K) [IsProper π]
    {A : X.Line} (ha : Big A) {G : Type} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] :
    letI := π.spFn.toAlgebra
    ∀ {v : FlagOrder K X.Fn G}, Grid v d →
    ∃ r : ℕ, 0 < r ∧ ∀ (L : X.Line) (k : ℕ), 0 < k →
      h0 π L * k ^ d ≤ h0 π ((L * A ^ r) ^ k) := by
  let := π.spFn.toAlgebra
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  intro v b
  obtain ⟨r,hr,z,hz,hb⟩ := clearBox ha b.param
  refine ⟨r,hr,?_⟩
  intro L k hk
  have := finite_sections π L
  have := finite_sections π ((L * A ^ r) ^ k)
  refine b.count hk (sections π L) (sections π ((L * A ^ r) ^ k))
    (pow_ne_zero k hz) ?_
  rintro _ ⟨s,hs,rfl⟩ a
  obtain ⟨t,ht,et⟩ := hb k (fun i ↦ (a i).val) (fun i ↦ (a i).isLt.le)
  refine ⟨s^k * t,by rw [mul_pow]; exact (hs.pow _).mul ht,?_⟩
  rw [map_mul,map_pow,et,← mul_assoc]
  rfl

#print axioms clearBox
#print axioms growth_of_grid
end Positive.Active.Deng.Growth55
