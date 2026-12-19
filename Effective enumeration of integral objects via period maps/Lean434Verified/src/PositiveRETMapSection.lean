import PositiveRETMapClopen
import PositiveRETMapIso
import OAI.NumberTheory.Transcendence.Geo.Point.Sub

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem ret_section {P T : SchFT ℂ} (p : P ⟶ T) [Etale p.hom] [IsSeparated p.hom]
    (s : T.ratPt → P.ratPt) (hs : Continuous s) (he : ∀ t, p.pt (s t) = t) :
    ∃ a : T ⟶ P, a ≫ p = 𝟙 T ∧ ∀ t : T.ratPt, a.pt t = s t := by
  obtain ⟨U, hU⟩ := ret_clopen p s hs he
  let i := P.openImm U
  have hi (x : P.ratPt) : x ∈ Set.range i.pt ↔ x ∈ Set.range s := by
    rw [i.ratPt_mem_range, ← hU]
    change x.val.support ∈ Set.range U.ι ↔ _
    rw [U.range_ι]
    exact Iff.rfl
  have hsec (x : (P.openSub U).ratPt) : s ((i ≫ p).pt x) = i.pt x := by
    rw [SFT.pt_comp]
    obtain ⟨t, ht⟩ := (hi (i.pt x)).mp ⟨x, rfl⟩
    rw [← ht, he]
  have het : Etale (i ≫ p).hom := by
    change Etale ((P.openImm U).hom ≫ p.hom)
    infer_instance
  have hbij : Function.Bijective (fun x : (P.openSub U).ratPt => (i ≫ p).pt x) := by
    constructor
    · intro x y e
      have hxy := (hsec x).symm.trans ((congrArg s e).trans (hsec y))
      apply (P.openSub U).sectionEquiv.injective
      apply (cancel_mono (P.openImm U)).mp
      exact (SFT.sectionEquiv_pt i x).symm.trans
        ((congrArg P.sectionEquiv hxy).trans (SFT.sectionEquiv_pt i y))
    · intro t
      obtain ⟨x, hx⟩ := (hi (s t)).mpr ⟨t, rfl⟩
      exact ⟨x, (SFT.pt_comp i p x).trans ((congrArg p.pt hx).trans (he t))⟩
  have := ret_iso (i ≫ p) hbij
  have := SFT.isIso_of_hom (i ≫ p)
  refine ⟨inv (i ≫ p) ≫ i, by rw [Category.assoc, IsIso.inv_hom_id], ?_⟩
  intro t
  rw [SFT.pt_comp, ← hsec, ← SFT.pt_comp, IsIso.inv_hom_id, SFT.pt_id]

end Positive
