import PositiveRETMapGraph
import PositiveRETMapSection
import PositiveRETMapFaithful

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem ret_full {T V B : SchFT ℂ} (f : T ⟶ B) (q : V ⟶ B)
    [Etale q.hom] [IsSeparated q.hom]
    (u : T.ratPt → V.ratPt) (hc : Continuous u) (h : ∀ x, f.pt x = q.pt (u x)) :
    ∃ a : T ⟶ V, a ≫ q = f ∧ ∀ x : T.ratPt, a.pt x = u x := by
  let P : SchFT ℂ := ⟨pullback f.hom q.hom, pullback.fst _ _ ≫ T.π⟩
  let p : P ⟶ T := ⟨pullback.fst _ _, rfl⟩
  let r : P ⟶ V := ⟨pullback.snd f.hom q.hom, by
    change _ = pullback.fst f.hom q.hom ≫ T.π
    rw [← q.over, ← f.over, pullback.condition_assoc]⟩
  have sq : IsPullback p.hom r.hom f.hom q.hom := IsPullback.of_hasPullback _ _
  have : Etale p.hom := MorphismProperty.of_isPullback (P := @Etale) sq.flip inferInstance
  have : IsSeparated p.hom :=
    MorphismProperty.of_isPullback (P := @IsSeparated) sq.flip inferInstance
  obtain ⟨s, hs, he, hr⟩ := ret_graph f q p r sq u hc h
  obtain ⟨a, ha, ht⟩ := ret_section p s hs he
  have w : p ≫ f = r ≫ q := SFT.Hom.ext sq.w
  refine ⟨a ≫ r, ?_, fun x => ?_⟩
  · rw [Category.assoc, ← w, ← Category.assoc, ha, Category.id_comp]
  · rw [SFT.pt_comp, ht, hr]

#print axioms ret_full
#print axioms ret_faithful
end Positive
