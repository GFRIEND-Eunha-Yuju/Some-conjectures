import Q474.SingleBound
import Q474.ProductPresentation

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

set_option maxHeartbeats 900000 in
theorem total_bound
    (B D : X.IdealSheafData) (hB : HasNormalCrossings B) (hD : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A) (G : Presentation A)
    (first : Solvers.Contact π B.support) (second : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty)
    (ε : ℚ) (he : 0 < ε)
    {ι : Type} [Fintype ι] (M : ι → X.Line) (κ : ι → Type) [∀ i, Fintype (κ i)]
    (t : ∀ i, κ i → X.Raw) (ht : ∀ i, (M i).Generates (t i))
    (l : ℕ) (z : X.Raw)
    (hz : ((OAI.NumberTheory.Vojta.Geometry.logCanonical π B.support)^l *
      OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support / ∏ i, M i).Reg z) :
    ∃ (C : ℤ) (Z W : Set X), 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      IsClosed W ∧ W ≠ Set.univ ∧
      ∀ x : AlgPt π, supp x.val ∉ Z → supp x.val ∉ W → supp x.val ∉ B.support →
      supp x.val ∉ D.support → ∀ f : FieldOfDefinition x, Module.finrank K f.F ≤ 1 →
        let y := Comparison.schemePoint f.desc
        y.eval z ≠ 0 →
        (∑ i, projectiveHeight (fun j => y.eval (t i j))) ≤
          (l : ℝ) * first.count y + second.count y +
          ((l : ℝ) + 1) * (normalizedLogDiscriminant f.F + (ε : ℝ) * G.height y) + C := by
  obtain ⟨P,Q,h⟩ := summed_presentation π (FixedRank.represents_logCanonicalBundle π hB)
    (FixedRank.represents_logCanonicalBundle π hD) M κ t ht l z hz
  obtain ⟨c,Z,hc,hz₁,hn₁,hp₁⟩ := single_bound π B hB A line big P G first patch hp ε he
  obtain ⟨d,W,hd,hz₂,hn₂,hp₂⟩ := single_bound π D hD A line big Q G second patch hp ε he
  refine ⟨(l : ℤ)*c+d,Z,W,by positivity,hz₁,hn₁,hz₂,hn₂,?_⟩
  intro x hx hy hb hd' f hf y hne
  have h₁ := hp₁ x hx hb f hf
  have h₂ := hp₂ x hy hd' f hf
  apply le_trans (h f.F y hne)
  dsimp [y]
  push_cast
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) l)]

end Q474
