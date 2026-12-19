import DengWeightMap
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Pullback of zero-weight germs without any frame

Pullback is by composition on germs and is semilinear over the actual map of
analytic local rings. This does not use an étale hypothesis or a locally free
extension on either space. The source of the resulting linear map is scalar
extension along the analytic pullback, not an independently chosen free module. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false
variable {Y Z : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {W : Set Z.ratPt}
  {μ : Z ⟶ Y} {z : Z.ratPt} {κ : Type*}
  {V : OffOn D U → Type*} [∀ p, SeminormedAddCommGroup (V p)] [∀ p, NormedSpace ℂ (V p)]
  {m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p}
  {s : OffOn D U → κ → ℂ}

abbrev localPull (μ : Z ⟶ Y) (z : Z.ratPt) : HolOs (μ.pt z) →+* HolOs z :=
  (HolOs.pull μ.pt (μ.regAt_pt z)).toAlgHom.toRingHom

abbrev pullMetric (h : Set.MapsTo μ.pt W U)
    (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) :=
  fun p => m (restrictMapOn μ D h p)

/-- Growth persists at all neighbouring centres for the *same* representative. -/
theorem WeightNear.pullback (hs : WeightNear m (μ.pt z) s) (hD : IsClosed D)
    (hc : (boundaryIdeal D).IsCartier) (h : Set.MapsTo μ.pt W U) :
    WeightNear (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z
      (s ∘ restrictMapOn μ D h) := by
  constructor
  · filter_upwards [(punctOn_map μ D z h).eventually hs.1] with p hp k
    exact (hp k).comp (hol_down h p)
  obtain ⟨N, hN, hp⟩ := reduced_power μ hD
  filter_upwards [(μ.regAt_pt (k := .hol) z).continuousAt.tendsto.eventually hs.2] with x hx b
  obtain ⟨a⟩ := equation_exists hc (μ.pt x)
  obtain ⟨C, hC, hbound⟩ := a.local_bound b hp
  have ht := punctOn_val (μ.hom ⁻¹' D) x W
  exact (hx a).pullback_dvd (punctOn_map μ D x h) hC hN
    (ht.eventually ((punct_val _ _).eventually (b.pos (hD.preimage μ.hom.continuous))))
    (ht.eventually ((punct_nhds _ _).eventually hbound))

/-- Composition on vector-valued germs, including its action on scalars. -/
def weightPull (m : (p : OffOn D U) → (κ → ℂ) →ₗ[ℂ] V p) (z : Z.ratPt)
    (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier) (h : Set.MapsTo μ.pt W U) :
    weightStalk m (μ.pt z) →ₛₗ[localPull μ z]
      weightStalk (V := fun p => V (restrictMapOn μ D h p)) (pullMetric h m) z where
  toFun g := ⟨g.val.compTendsto _ (punctOn_map μ D z h), by
    obtain ⟨s, hs, he⟩ := g.property
    rw [← he, Germ.coe_compTendsto]
    exact ⟨_, hs.pullback hD hc h, rfl⟩⟩
  map_add' g g' := by
    apply Subtype.ext
    obtain ⟨s, _, hs⟩ := g.property
    obtain ⟨t, _, ht⟩ := g'.property
    change (g.val + g'.val).compTendsto _ (punctOn_map μ D z h) =
      g.val.compTendsto _ (punctOn_map μ D z h) + g'.val.compTendsto _ (punctOn_map μ D z h)
    rw [← hs, ← ht, ← Germ.coe_add, Germ.coe_compTendsto, Germ.coe_compTendsto,
      Germ.coe_compTendsto, ← Germ.coe_add]
    rfl
  map_smul' a g := by
    apply Subtype.ext
    obtain ⟨s, _, hs⟩ := g.property
    change (punctureHom D (μ.pt z) U a • g.val).compTendsto _ (punctOn_map μ D z h) =
      punctureHom (μ.hom ⁻¹' D) z W (localPull μ z a) • g.val.compTendsto _ (punctOn_map μ D z h)
    rw [← hs]
    change (↑((fun p : OffOn D U => a.rep p.val.val) • s) :
        Germ (punctOn D (μ.pt z) U) (κ → ℂ)).compTendsto _ (punctOn_map μ D z h) = _
    rw [Germ.coe_compTendsto, Germ.coe_compTendsto]
    change _ = (↑((fun p : OffOn (μ.hom ⁻¹' D) W => (localPull μ z a).rep p.val.val) •
      (s ∘ restrictMapOn μ D h)) : Germ (punctOn (μ.hom ⁻¹' D) z W) (κ → ℂ))
    apply Germ.coe_eq.mpr
    have ht := (punct_nhds (μ.hom ⁻¹' D) z).comp (punctOn_val _ _ W)
    filter_upwards [ht.eventually (HolOs.rep_pull μ.pt (μ.regAt_pt z) a)] with p hp
    exact congrArg (fun c : ℂ => c • s (restrictMapOn μ D h p)) hp.symm

theorem weightPull_apply (hD : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (h : Set.MapsTo μ.pt W U) (g : weightStalk m (μ.pt z)) :
    (weightPull m z hD hc h g).val = g.val.compTendsto _ (punctOn_map μ D z h) := rfl

#print axioms WeightNear.pullback
#print axioms weightPull
end Positive.Active.Deng
end
