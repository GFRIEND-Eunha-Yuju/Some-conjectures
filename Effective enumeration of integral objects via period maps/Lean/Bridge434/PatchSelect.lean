import PatchTestCorrect
import PatchSearch

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q478.External

theorem patchIndex_correct {K : Type} [Field K] [NumberField K]
    {X : Scheme.{0}} [Nonempty X] {π : X ⟶ Sp K}
    {e : ProjectiveEmbedding π} {q : EqProjective} {α : K} {c : Coeff}
    (hc : c.Represents α) (hq : q.Encodes α e) :
    ∃ i : Fin e.n, patchIndex c q = i.val ∧ ((e.patch i).U : Set X).Nonempty := by
  obtain ⟨j, hj⟩ := exists_standard_patch e
  have he : ∃ i < q.1, patchTest c (q.chart i) = true :=
    ⟨j.val, j.isLt.trans_eq hq.1.symm, (patchTest_correct hc (hq.chart j)).mpr hj⟩
  obtain ⟨hi, ht⟩ := patchIndex_spec c q he
  let i : Fin e.n := ⟨patchIndex c q, hi.trans_eq hq.1⟩
  exact ⟨i, rfl, (patchTest_correct hc (hq.chart i)).mp ht⟩

#print axioms patchIndex_correct

end Q478.External
