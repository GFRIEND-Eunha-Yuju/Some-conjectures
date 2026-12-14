import Q474.RationalPoint
import Q474.ProjectedBound
import Q474.Counter.ContactCount

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Transcendence.Arith

namespace Q474
noncomputable section
variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π]

local instance groundNumber : NumberField (ground K) := NumberField.of_module_finite K _

set_option maxHeartbeats 800000 in
theorem rational_projected_bound
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (hbig : OAI.NumberTheory.Vojta.Geometry.Big
      (OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support))
    {ι : Type} [Fintype ι] (N : X.Line) (t : ι → X.Raw) (ht : N.Generates t)
    (contact : Solvers.Contact π D.support)
    (patch : Patch π) (hp : (patch.U : Set X).Nonempty) :
    ∃ (a : ℕ) (C : ℤ) (Z : Set X),
      0 < a ∧ 0 < C ∧ IsClosed Z ∧ Z ≠ Set.univ ∧
      ∀ x : Pt π (ground K), supp x.val ∉ Z → supp x.val ∉ D.support →
      ∀ (T : Finset (FinPlace (ground K))) (m : ℕ), 0 < m →
        (∀ v : FinPlace (ground K), v ∉ T → v.valuation (ground K) (m : ground K) = 1 →
          ¬ contact.hit (Comparison.schemePoint x) v) →
        projectiveHeight (fun j => (Comparison.schemePoint x).eval (t j)) ≤
          a * (Real.log m + ∑ v ∈ T, primeWeight v) +
            a * (normalizedLogDiscriminant (ground K) + (C : ℝ)) := by
  obtain ⟨a,C,Z,ha,hC,hZ,hn,h⟩ := projected_bound π D nc hbig N t ht contact patch hp
  refine ⟨a,C,Z,ha,hC,hZ,hn,?_⟩
  intro x hx hd T m hm ht'
  have he : supp (extendPoint x).val = supp x.val := rationalSupport x
  have h' := h (extendPoint x) (by rwa [he]) (by rwa [he]) (rationalField x) (rationalDegree x)
  have hcount := Counter.boundary_count contact (Comparison.schemePoint x) T m hm ht'
  refine h'.trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  change contact.count (Comparison.schemePoint x) + normalizedLogDiscriminant (ground K) + _ ≤ _
  linarith only [hcount]

end
end Q474
