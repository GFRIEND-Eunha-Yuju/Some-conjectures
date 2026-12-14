import Q474.EffectiveGap

open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.EffectiveVojta.Solvers
open AlgebraicGeometry OAI.NumberTheory.Vojta
namespace Q474

attribute [local instance] FieldOfDefinition.num

/-- On the log-general-type quotient, use the very same height for the
error and the logarithmic canonical bundle. -/
theorem prefix_of_lift {K ι : Type*} [Field K] [NumberField K] [Finite ι]
    {P : Problem} {Z : Set P.X} {C : ℤ}
    (hc : P.Correct Z C) (p : Lift P) (hp : p.off Z)
    (he : P.ε = 1/2) (hsame : P.hA.height p.lift = P.hKD.height p.lift)
    (x : ι → K) (i j : ι) (hj : x j ≠ 0)
    (u : K) (m a b : ℕ) (hm : 0 < m)
    (hcoord : x i / x j = ((m : K)^a / (m : K)^b) * u^m)
    (k : ℕ) (hproj : projectiveHeight x ≤ (k : ℝ) * P.hKD.height p.lift)
    (hcount : p.count ≤ Real.log m)
    (scale : ℝ) (hscale : 0 < scale) (hu : 1 ≤ scale * height u)
    (B D : ℕ) (hb : scale * (2 * k + (a : ℝ) + b) ≤ B)
    (hd : scale * (2 * k * (normalizedLogDiscriminant p.field.F + (C : ℝ))) ≤ D) :
    m ≤ cutoff B D := by
  have h := p.estimate hc hp
  unfold Lift.correction at h
  rw [hsame, he] at h
  norm_num at h
  have h' : P.hKD.height p.lift ≤
      2 * Real.log m + 2 * (normalizedLogDiscriminant p.field.F + C) := by
    linarith only [h,hcount]
  apply orbit_prefix x i j hj u (m : K) (by exact_mod_cast hm.ne') m a b hcoord
    (time_height m hm).le (2*k) _ scale hscale hu B D hb hd
  linarith only [hproj,mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg (α := ℝ) k)]

/-- Finite union of exceptional components: combine the computed bounds
without searching for the largest actual orbit hit. -/
theorem cover_bound {ι : Type*} (s : Finset ι) (hit : ι → ℕ → Prop)
    (cut : ι → ℕ) (bound : ∀ i ∈ s, ∀ m, hit i m → m ≤ cut i)
    (m : ℕ) (h : ∃ i ∈ s, hit i m) : m ≤ s.sup cut := by
  obtain ⟨i,hi,hmi⟩ := h
  exact (bound i hi m hmi).trans (Finset.le_sup hi)

end Q474
