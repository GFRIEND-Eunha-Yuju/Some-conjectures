import Q474.OrbitPresentation
import OAI.NumberTheory.Vojta.Comparison.Counting

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π] {ι : Type} [Fintype ι]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

theorem single_bound (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (contact : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty)
    (ε : ℚ) (he : 0 < ε) :
    ∃ (C : ℤ) (Z : Set X), 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ x : AlgPt π, supp x.val ∉ Z → supp x.val ∉ D.support →
      ∀ f : FieldOfDefinition x, Module.finrank K f.F ≤ 1 →
        H.height (Comparison.schemePoint f.desc) ≤
          contact.count (Comparison.schemePoint f.desc) + normalizedLogDiscriminant f.F +
          (ε : ℝ) * G.height (Comparison.schemePoint f.desc) + (C : ℝ) := by
  let P := projectiveInput π D nc A line big H G contact patch hp ε he
  obtain ⟨α,u,hu⟩ := Solvers.coverage P
  obtain ⟨s,_,hs⟩ := Solvers.solve_correct
  obtain ⟨e,C,_,hc,p,_,hz,hne,hcorrect⟩ := hs u P α hu
  refine ⟨C,P.exception α p e.2,hc,hz,hne,?_⟩
  intro x hZ hD f hf
  have h := (hcorrect x hZ hD f hf).2 ⟨x.val⟩ (Category.comp_id _)
  change H.height (Comparison.schemePoint x) ≤ contact.count (Comparison.schemePoint f.desc) +
    normalizedLogDiscriminant f.F + (ε : ℝ) *
      G.height (Comparison.schemePoint x) + (C : ℝ) at h
  have hpt : (Comparison.schemePoint f.desc).map f.F.val.toRingHom =
      Comparison.schemePoint x := Scheme.pt.ext f.extends_eq
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  rw [← hpt, Presentation.height_map, Presentation.height_map] at h
  exact h

end Q474
