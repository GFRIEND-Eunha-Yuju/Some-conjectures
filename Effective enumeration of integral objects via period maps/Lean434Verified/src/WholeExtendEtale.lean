import WholeSurjective

/-! # Extending a finite étale map across a coproduct inclusion

Embed the target as a clopen summand, then apply `finite_etale_coprod_id` to the composite.
No surjectivity on the original summand is assumed.
-/

open AlgebraicGeometry CategoryTheory Limits

namespace Positive.Whole

universe u
variable {V N : Scheme.{u}}

/-- The left summand is open, and its complement is the open right summand. -/
theorem coprod_inl_open_closed (N W : Scheme.{u}) :
    IsOpenImmersion (coprod.inl : N ⟶ N ⨿ W) ∧ IsClosedImmersion (coprod.inl : N ⟶ N ⨿ W) ∧
    IsFinite (coprod.inl : N ⟶ N ⨿ W) ∧ Etale (coprod.inl : N ⟶ N ⨿ W) := by
  have hc : IsClosedImmersion (coprod.inl : N ⟶ N ⨿ W) := by
    refine .of_isPreimmersion _ ?_
    rw [(isCompl_range_inl_inr N W).eq_compl]
    exact (coprod.inr : W ⟶ N ⨿ W).isOpenEmbedding.isOpen_range.isClosed_compl
  exact ⟨inferInstance, hc, inferInstance, inferInstance⟩

/-- Postcomposing with the left inclusion preserves both finiteness and étaleness. -/
theorem finite_etale_comp_inl (q : V ⟶ N) [IsFinite q] [Etale q] (W : Scheme.{u}) :
    IsFinite (q ≫ (coprod.inl : N ⟶ N ⨿ W)) ∧ Etale (q ≫ (coprod.inl : N ⟶ N ⨿ W)) := by
  obtain ⟨_, _, hf, he⟩ := coprod_inl_open_closed N W
  exact ⟨inferInstance, inferInstance⟩

/-- One may adjoin any finite map to the enlarged target, not only the identity. -/
theorem finite_coprod_desc_inl {T W : Scheme.{u}} (q : V ⟶ N) [IsFinite q]
    (r : T ⟶ N ⨿ W) [IsFinite r] : IsFinite (coprod.desc (q ≫ coprod.inl) r) := by
  have hf := (coprod_inl_open_closed N W).2.2.1
  infer_instance

/-- Add a section over the whole enlarged target, retaining the given map on the open `V`. -/
theorem extend_finite_etale (q : V ⟶ N) [IsFinite q] [Etale q] (W : Scheme.{u}) :
    ∃ (V' : Scheme.{u}) (q' : V' ⟶ N ⨿ W) (_ : IsFinite q') (_ : Etale q')
      (_ : Surjective q') (v : V ⟶ V'), IsOpenImmersion v ∧ v ≫ q' = q ≫ coprod.inl := by
  obtain ⟨hf, he⟩ := finite_etale_comp_inl q W
  obtain ⟨hf', he', hs, hv, eq⟩ := finite_etale_coprod_id (q ≫ (coprod.inl : N ⟶ N ⨿ W))
  exact ⟨V ⨿ (N ⨿ W), coprod.desc (q ≫ coprod.inl) (𝟙 (N ⨿ W)), hf', he', hs, coprod.inl, hv, eq⟩

#print axioms coprod_inl_open_closed
#print axioms finite_etale_comp_inl
#print axioms finite_coprod_desc_inl
#print axioms extend_finite_etale

end Positive.Whole
