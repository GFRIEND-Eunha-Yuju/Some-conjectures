import Q476.GeomGenericLift
import Q476.GeomGenericDegree

namespace Q476.GenericEndomorphism

open MvPolynomial

theorem lift {L E σ : Type*} [Field L] [Field E] [Algebra L E]
    (f w : σ → E) (generates : IntermediateField.adjoin L (Set.range f) = ⊤)
    (relations : ∀ p : MvPolynomial σ L, aeval w p = 0 ↔ aeval f p = 0) :
    ∃ φ : E →ₐ[L] E, ∀ i, φ (f i) = w i := by
  let q : MvPolynomial σ L →ₐ[L] E := aeval f
  have htop : IntermediateField.adjoin L (q.range : Set E) = ⊤ := by
    apply top_le_iff.mp
    rw [← generates]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin L _ ((AlgHom.mem_range q).mpr ⟨X i, aeval_X _ _⟩)
  have : IsFractionRing q.range E := GeomGenericDegree.fraction q.range htop
  obtain ⟨η, inj, he⟩ := GeomGenericLift.descend q.rangeRestrict (aeval w)
    q.rangeRestrict_surjective (fun p => (relations p).trans
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
  refine ⟨IsFractionRing.liftAlgHom inj, fun i => ?_⟩
  have h : algebraMap q.range E (q.rangeRestrict (X i)) = f i := aeval_X _ _
  rw [← h, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  exact (he (X i)).trans (aeval_X _ _)

end Q476.GenericEndomorphism

