import Q474.RationalBounds
import Q474.Counter.TotalContact

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

open scoped NumberField Classical
local instance groundNumberTotal : NumberField (ground K) := NumberField.of_module_finite K _
set_option maxHeartbeats 1100000 in

theorem rational_total_bound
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
      ∀ x : Pt π (ground K), supp x.val ∉ Z → supp x.val ∉ W →
      supp x.val ∉ B.support → supp x.val ∉ D.support →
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
  obtain ⟨C,Z,W,hC,hZ,hn,hW,hq,h⟩ := total_bound π B D hB hD A line big G first second
    patch hp ε he M κ t ht l z hz
  refine ⟨C,Z,W,hC,hZ,hn,hW,hq,?_⟩
  intro x h₁ h₂ hb hd y hy T m hm n v hv hf hs
  have heq : supp (extendPoint x).val = supp x.val := rationalSupport x
  have h' := h (extendPoint x) (by rwa [heq]) (by rwa [heq]) (by rwa [heq])
    (by rwa [heq]) (rationalField x) (rationalDegree x) hy
  exact Counter.total_of_reductions first second y l T m hm v hv hf hs h'

end Q474
