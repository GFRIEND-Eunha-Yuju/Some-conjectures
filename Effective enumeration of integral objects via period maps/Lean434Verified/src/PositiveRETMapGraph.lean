import PositiveRETMapSurj
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem ret_graph {T V B P : SchFT ℂ} (f : T ⟶ B) (q : V ⟶ B)
    (p : P ⟶ T) (r : P ⟶ V) (sq : IsPullback p.hom r.hom f.hom q.hom)
    (u : T.ratPt → V.ratPt) (hc : Continuous u) (h : ∀ x, f.pt x = q.pt (u x)) :
    ∃ s : T.ratPt → P.ratPt, Continuous s ∧ (∀ x, p.pt (s x) = x) ∧
      ∀ x, r.pt (s x) = u x := by
  have ex (x : T.ratPt) : ∃ y : P.ratPt, p.pt y = x ∧ r.pt y = u x :=
    ⟨⟨sq.ptLift x.val (u x).val (congrArg Subtype.val (h x)),
       by erw [← p.over, Scheme.pt.pt_comp, IsPullback.ptLift_fst, x.property]⟩,
      Subtype.ext (sq.ptLift_fst _ _ (congrArg Subtype.val (h x))),
      Subtype.ext (sq.ptLift_snd _ _ (congrArg Subtype.val (h x)))⟩
  choose s hp hr using ex
  refine ⟨s, ?_, hp, hr⟩
  apply continuous_induced_rng.mpr
  apply sq.isEmbedding_pt.isInducing.continuous_iff.mpr
  change Continuous (fun x => ((p.pt (s x)).val, (r.pt (s x)).val))
  simp only [hp, hr]
  exact continuous_subtype_val.prodMk (continuous_subtype_val.comp hc)

end Positive

