import PositiveRETNormalOpen
import OAI.NumberTheory.Transcendence.Geo.An.Connectivity
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Smooth
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Curves.PathTopology
import Mathlib.Topology.Connected.LocallyPathConnected

open AlgebraicGeometry CategoryTheory Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves

namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 4000
set_option backward.isDefEq.respectTransparency false

theorem ret_ratPt_connected (X : SchFT ℂ) [ConnectedSpace X.X] :
    ConnectedSpace X.ratPt := by
  haveI : GeometricallyConnected X.π :=
    X.π.geometricallyConnected_iff_of_algClosed.mpr inferInstance
  exact X.π.connected_an (Sp.pt (RingHom.id ℂ))

theorem ret_resolve_quotient {Y X : SchFT ℂ} (r : Y ⟶ X) [IsProper r.hom]
    {U : Scheme.{0}} (j : U ⟶ Y.X) (hd : DenseRange (j ≫ r.hom)) :
    IsQuotientMap (r.pt : Y.ratPt → X.ratPt) := by
  have hr : Dense (Set.range r.hom) :=
    Dense.mono (by rintro _ ⟨u, rfl⟩; exact ⟨j u, rfl⟩) hd
  have he : Set.range r.hom = Set.univ :=
    r.hom.isClosedMap.isClosed_range.closure_eq.symm.trans hr.closure_eq
  have hp : IsProperMap (r.pt : Y.ratPt → X.ratPt) := r.hom.isProperMap_an r.over
  refine hp.isClosedMap.isQuotientMap hp.continuous fun x => (r.ratPt_mem_range x).mpr ?_
  rw [he]
  trivial

theorem ret_normal_locallyPathConnected (X : SchFT ℂ) [IsQuasiProjective X.π]
    [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) :
    LocallyPathConnectedSpace X.ratPt := by
  letI : Resolution := Resolution.assemblyStep
  obtain ⟨U, hs, hd, _⟩ := ret_normal_smooth_open X hn
  obtain ⟨Y, r, j, hy, hr, _, _, he, _⟩ := positiveResolveRETModel X U.ι hs
  have hq := ret_resolve_quotient r j (he.symm ▸ hd)
  have : LocallyPathConnectedSpace Y.ratPt :=
    OAI.NumberTheory.Transcendence.Analytic.CManifold.lpc (Y.pt (Sp.pt (RingHom.id ℂ)))
  exact hq.locallyPathConnectedSpace

#print axioms ret_normal_locallyPathConnected
end Positive
