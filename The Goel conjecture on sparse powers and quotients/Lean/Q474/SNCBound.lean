import Q474.GroundPoint
import Q474.Geometry.GraphPoint
import OAI.NumberTheory.EffectiveVojta.AffinePatchCover

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

open scoped NumberField Classical
local instance groundNumberSurface : NumberField (ground K) := NumberField.of_module_finite K _
set_option maxHeartbeats 1100000 in

theorem snc_bound
    (B D : Set X) (hB : OAI.NumberTheory.Vojta.Geometry.SNC π B)
    (hD : OAI.NumberTheory.Vojta.Geometry.SNC π D)
    (A : X.Modules) (line : IsLine A) (big : Big π A) (G : Presentation A)
    (first : Solvers.Homogeneous π B) (second : Solvers.Homogeneous π D)
    (ε : ℚ) (he : 0 < ε)
    {ι : Type} [Fintype ι] (M : ι → X.Line) (κ : ι → Type) [∀ i, Fintype (κ i)]
    (t : ∀ i, κ i → X.Raw) (ht : ∀ i, (M i).Generates (t i))
    (l : ℕ) (z : X.Raw)
    (hz : ((OAI.NumberTheory.Vojta.Geometry.logCanonical π B)^l *
      OAI.NumberTheory.Vojta.Geometry.logCanonical π D / ∏ i, M i).Reg z) :
    ∃ (C : ℤ) (Z W : Set X), 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      IsClosed W ∧ W ≠ Set.univ ∧
      ∀ x : Pt π (ground K), supp x.val ∉ Z → supp x.val ∉ W →
      supp x.val ∉ B → supp x.val ∉ D →
        let y := Comparison.schemePoint x
        y.eval z ≠ 0 →
        ∀ (T : Finset (FinPlace (ground K))) (m : ℕ), 0 < m →
        ∀ {n : ℕ} (v : Fin n → ground K) (hv : ∀ i, v i ≠ 0),
        (∀ w : FinPlace (ground K), w ∉ T → w.valuation (ground K) (m : ground K) = 1 →
          ¬ first.hit y w) →
        (∀ w : FinPlace (ground K), w ∉ T → w.valuation (ground K) (m : ground K) = 1 →
          second.hit y w → w.valuation (ground K) (∏ i, v i) < 1) →
        (∑ i, projectiveHeight (fun j => y.eval (t i j))) ≤
          radical (Counter.radicalPlaces T m v hv) v +
          (((l : ℝ) + 1) * (Real.log m + (∑ w ∈ T, primeWeight w) +
            (normalizedLogDiscriminant (ground K) + (ε : ℝ) * G.height y)) + C) := by
  obtain ⟨patch, hp, _⟩ := Patch.exists_mem_patch_le π (U := ⊤) (x := genericPoint X) trivial
  obtain ⟨nc₁,h₁⟩ := snc_on_support π B hB
  obtain ⟨nc₂,h₂⟩ := snc_on_support π D hD
  revert first second hz
  rw [← h₁, ← h₂]
  intro first second hz
  exact rational_total_bound π _ _ nc₁ nc₂ A line big G (.inr first) (.inr second)
    patch ⟨_, hp⟩ ε he M κ t ht l z hz

end Q474
