import Q473.Division.FiniteSubgroupModel
import Q473.Division.QuotientDescent

noncomputable section
open CategoryTheory AlgebraicGeometry Q473.Variety Q473.DepthBridge
namespace Q473.Division

/-- The kernel over the ground field has order equal to the prescribed
geometric cardinality. The kernel formula holds over every test scheme. -/
theorem finite_etale_quotient_model (h : FiniteEtaleQuotients)
    {K : Type} [Field K] [NumberField K] (A : AbelianVariety K) (W : AddSubgroup A.Points)
    (hf : (W : Set A.Points).Finite)
    (hs : ∀ z : Field.absoluteGaloisGroup K,
      Set.MapsTo (z • ·) (W : Set A.Points) (W : Set A.Points)) :
    ∃ (B : AbelianVariety K) (f : GroundMap A B)
      (Y : Over (Spec (.of K))) (j : Y ⟶ A.obj),
      IsFinite (isogenyMap f).left ∧ Etale (isogenyMap f).left ∧
      Surjective (isogenyMap f).left ∧ f.pts.ker = W ∧
      IsFinite Y.hom ∧ Etale Y.hom ∧ IsClosedImmersion j.left ∧
      finiteEtaleOrder Y = Nat.card W ∧
      ∀ T (x : A.sections T), f.app T x = 0 ↔ ∃ y : T ⟶ Y, ClosedField.ambient j y = x := by
  obtain ⟨Y,j,hfi,het,hj,hsub,horder,hm⟩ := finite_subgroup_model A W hf hs
  obtain ⟨B,f,hf',he,hsur,hker⟩ := h A Y j hfi het hj hsub
  have eq : f.pts.ker = W := by
    ext x
    exact (hker (geometricSpec K) x).trans (hm x).symm
  exact ⟨B,f,Y,j,hf',he,hsur,eq,hfi,het,hj,horder,hker⟩

/-- Exactness on geometric points and factorization over the ground field. -/
theorem quotients_of_finite_etale (h : FiniteEtaleQuotients) : FiniteSubgroupQuotients := by
  intro K _ _ A W hf hs
  obtain ⟨B,f,_,_,_,he,hsur,eq,_⟩ := finite_etale_quotient_model h A W hf hs
  refine ⟨B,f,surjective_geometric f,eq,?_⟩
  intro D g hg
  exact factor_quotient f g (by rw [eq]; exact hg)

end Q473.Division
