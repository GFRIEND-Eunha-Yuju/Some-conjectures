import Q474.OrbitPresentation
import OAI.NumberTheory.Vojta.Comparison.Counting

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Arith
namespace Q474

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π] {ι : Type} [Fintype ι]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num

/-- A projective height bound on the complement of a proper closed set.
The embedding height is the actual tuple height. -/
theorem projected_bound
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (hbig : OAI.NumberTheory.Vojta.Geometry.Big
      (OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support))
    (N : X.Line) (t : ι → X.Raw) (ht : N.Generates t)
    (contact : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty) :
    ∃ (a : ℕ) (C : ℤ) (Z : Set X),
      0 < a ∧ 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ (x : AlgPt π), supp x.val ∉ Z → supp x.val ∉ D.support →
      ∀ f : FieldOfDefinition x, Module.finrank K f.F ≤ 1 →
        projectiveHeight (fun j => (Comparison.schemePoint f.desc).eval (t j)) ≤
          a * (contact.count (Comparison.schemePoint f.desc) +
            normalizedLogDiscriminant f.F + (C : ℝ)) := by
  obtain ⟨a,A,H,G,ha,hl,hb,he⟩ := orbit_presentation π D nc hbig N t ht
  let P := projectiveInput π D nc A hl hb H G contact patch hp (1 / (a : ℚ)) (by positivity)
  obtain ⟨α,u,hu⟩ := Solvers.coverage P
  obtain ⟨s,_,hs⟩ := Solvers.solve_correct
  obtain ⟨e,C,_,hc,p,_,hz,hne,hcorrect⟩ := hs u P α hu
  refine ⟨a,C,P.exception α p e.2,ha,hc,hz,hne,?_⟩
  intro x hZ hD f hf
  have h := (hcorrect x hZ hD f hf).2 ⟨x.val⟩ (Category.comp_id _)
  change H.height (Comparison.schemePoint x) ≤ contact.count (Comparison.schemePoint f.desc) +
    normalizedLogDiscriminant f.F + (((1 / (a : ℚ)) : ℚ) : ℝ) *
      G.height (Comparison.schemePoint x) + (C : ℝ) at h
  have hpt : (Comparison.schemePoint f.desc).map f.F.val.toRingHom =
      Comparison.schemePoint x := Scheme.pt.ext f.extends_eq
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  rw [← hpt, Presentation.height_map, Presentation.height_map, he] at h
  push_cast at h
  have hap : (0 : ℝ) < a := by exact_mod_cast ha
  have h' := mul_le_mul_of_nonneg_left h hap.le
  rw [mul_add, mul_add, ← mul_assoc (a : ℝ) (1 / (a : ℝ)), mul_one_div_cancel hap.ne', one_mul] at h'
  linarith only [h']

end Q474
