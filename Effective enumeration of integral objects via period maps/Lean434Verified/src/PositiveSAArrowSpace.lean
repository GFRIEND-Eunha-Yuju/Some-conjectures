import OAI.NumberTheory.Transcendence.Geo.SA.Scheme
import OAI.NumberTheory.Transcendence.Geo.Point.Section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Geo
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem saArrowRestriction {R X : SchFT ℂ} (s t : R ⟶ X)
    {U V : Set X.ratPt} (hU : SA Set.univ (fun x => x ∈ U))
    (hV : SA Set.univ (fun x => x ∈ V)) :
    SA Set.univ (fun r : R.ratPt => s.pt r ∈ U ∧ t.pt r ∈ V) := by
  have hs : SA Set.univ (s.pt : R.ratPt → X.ratPt) := SA.sft_pt s
  have ht : SA Set.univ (t.pt : R.ratPt → X.ratPt) := SA.sft_pt t
  exact (hU.comp hs).and (hV.comp ht)

theorem saArrowSpace {R X : SchFT ℂ} (s t : R ⟶ X)
    {U V : Set X.ratPt} (hU : SA Set.univ (fun x => x ∈ U))
    (hV : SA Set.univ (fun x => x ∈ V)) :
    SASpace Set.univ {r : R.ratPt // s.pt r ∈ U ∧ t.pt r ∈ V} := by
  have : SASpace Set.univ R.ratPt :=
    inferInstanceAs (SASpace Set.univ (R.π.An (Sp.pt (RingHom.id ℂ))))
  exact SASpace.subtype (saArrowRestriction s t hU hV)

#print axioms saArrowSpace
end Positive
