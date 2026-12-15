import PositiveRETNormalConnected
import PositiveResolveRETFiber
import PositiveRETPreimage
import PositiveRETSmoothId
import OAI.NumberTheory.Transcendence.Geo.An.SFTPlots

open AlgebraicGeometry CategoryTheory Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic

namespace Positive
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_normal_resolution (X : SchFT ℂ) [IsQuasiProjective X.π]
    [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x)) :
    ∃ (Y : SchFT ℂ) (r : Y ⟶ X), Smooth Y.π ∧ IsProper r.hom ∧
      (∀ b : X.ratPt, IsConnected ((r.pt : Y.ratPt → X.ratPt) ⁻¹' {b})) ∧
      (∀ U : Set X.ratPt, IsConnected U → IsConnected (r.pt ⁻¹' U)) ∧
      (∀ U : Set X.ratPt, U.Nonempty → (r.pt ⁻¹' U).Nonempty) := by
  letI : Resolution := Resolution.assemblyStep
  obtain ⟨U, hs, _, hu⟩ := ret_normal_smooth_open X hn
  obtain ⟨Y, r, j, hy, hr, hj, hd, he, _⟩ := positiveResolveRETModel X U.ι hs
  have := Smooth.isReduced Y.π
  have : IsDominant j := ⟨hd⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have hl := resolveLLP_of_comp j r.hom (he.symm ▸ hu)
  have hf (b : X.ratPt) : IsConnected ((r.pt : Y.ratPt → X.ratPt) ⁻¹' {b}) :=
    isConnected_iff_connectedSpace.mpr
      (retFiber r (Sp.pt (RingHom.id ℂ)) b (resolveFiberFull r.hom hl b.val))
  have hp : IsProperMap (r.pt : Y.ratPt → X.ratPt) := r.hom.isProperMap_an r.over
  have sur : Function.Surjective (r.pt : Y.ratPt → X.ratPt) := fun b => (hf b).1
  exact ⟨Y, r, hy, hr, hf, fun _ h => ret_connected_preimage _ hp.isClosedMap hf h,
    fun _ h => h.preimage sur⟩

variable (X : SchFT ℂ) [IsQuasiProjective X.π] [IrreducibleSpace X.X]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))

include hn

theorem ret_normal_id {U : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)
    {f g : X.ratPt → ℂ} (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x)
    {x : X.ratPt} (hx : x ∈ U) (he : f =ᶠ[𝓝 x] g) : Set.EqOn f g U := by
  obtain ⟨Y, r, hy, _, hfi, hcon, _⟩ := ret_normal_resolution X hn
  have sur : Function.Surjective (r.pt : Y.ratPt → X.ratPt) := fun b => (hfi b).1
  obtain ⟨a, rfl⟩ := sur x
  have hp : Continuous (r.pt : Y.ratPt → X.ratPt) := r.continuous_pt _
  have eq : Set.EqOn (f ∘ r.pt) (g ∘ r.pt) (r.pt ⁻¹' U) :=
    ret_smooth_id (ho.preimage hp) (hcon U hc)
      (fun y h => (hf _ h).comp (r.regAt_pt y)) (fun y h => (hg _ h).comp (r.regAt_pt y))
      (x := a) hx (he.comp_tendsto hp.continuousAt)
  intro z hz
  obtain ⟨y, rfl⟩ := sur z
  exact eq (show y ∈ r.pt ⁻¹' U from hz)

theorem ret_normal_id_open {U V : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)
    {f g : X.ratPt → ℂ} (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x)
    (hv : IsOpen V) (hne : V.Nonempty) (hsub : V ⊆ U) (he : Set.EqOn f g V) :
    Set.EqOn f g U := by
  obtain ⟨x, hx⟩ := hne
  exact ret_normal_id X hn ho hc hf hg (hsub hx) ((hv.eventually_mem hx).mono fun _ h => he h)

#print axioms ret_normal_id
end Positive
