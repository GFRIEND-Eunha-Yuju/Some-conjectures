import SystemHiggsStep
import OriginalDescent

/-! # Local circle tests on the normalization atlas

The test is performed at the circle itself by following the original frames
through the atlas. It uses no global base point, path connecting the circle
to a base point, or choice of a covering of the coarse open. -/
noncomputable section
open Set Topology Q478.Cover
namespace Positive.PathGeneration.Window
open TransportAdapter
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {X R U V E Y : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace Y]
    {s t : R → X} {e : X → R} {m : Composition s t}
    {f : E → X} {L : R → E → E} {v : Y → V} {x y : V}
    (W : Window s t U V) (hf : IsCoveringMap f) (h : ActionLaws s t e m f L)

/-- At any chosen lift of the centre of a based loop, every subdivision
and every choice of overlap arrows representing the loop fixes all frames. -/
def FixedLoop (γ : Path.Homotopic.Quotient x x) : Prop :=
  ∀ (u : W.base ⁻¹' {x}) w, W.Represents u u γ w → ∀ z, w.follow hf h z = z

theorem fixedLoop_iff (hv : IsCoveringMap v) (A : W.Comparison f L v)
    (γ : Path.Homotopic.Quotient x x) :
    W.FixedLoop hf h γ ↔ ∀ z, hv.monodromy γ z = z := by
  constructor
  · intro H z
    obtain ⟨u,hu⟩ := W.onto x
    let u' : W.base ⁻¹' {x} := ⟨u,hu⟩
    have hw := W.travel_spec u' u' γ
    apply (A.over u').injective
    exact (hw.apply A hf h hv z).symm.trans (H u' _ hw _)
  · intro H u w hw z
    obtain ⟨y,rfl⟩ := (A.over u).surjective z
    exact (hw.apply A hf h hv y).trans (congrArg (A.over u) (H y))

omit [TopologicalSpace R] in
theorem monodromy_change (hv : IsCoveringMap v) (p : Path x y) (γ : FundamentalGroup V y) :
    (∀ z, hv.monodromy ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm γ).toPath z = z) ↔
      ∀ z, hv.monodromy γ.toPath z = z := by
  let r := Path.Homotopic.Quotient.mk p
  change (∀ z, hv.monodromy (r.trans (γ.toPath.trans r.symm)) z = z) ↔ _
  constructor
  · intro H z
    have he := congrArg (hv.monodromy r) (H (hv.monodromy r.symm z))
    simp only [← hv.monodromy_trans_apply,Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.trans_refl,
      hv.monodromy_refl] at he
    rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at he
    exact he
  · intro H z
    rw [hv.monodromy_trans_apply,hv.monodromy_trans_apply,H,← hv.monodromy_trans_apply,
      Path.Homotopic.Quotient.trans_symm,hv.monodromy_refl]
    rfl

#print axioms fixedLoop_iff
#print axioms monodromy_change
end Positive.PathGeneration.Window

open AlgebraicGeometry CategoryTheory Bridge434.Cech OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Vojta.Geometry
open Q478.Cover.BoundaryInertia
namespace Positive.Active
open PathGeneration PathGeneration.LocalSystem TransportAdapter OrderComparison TransverseOrders
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {X E V : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace V]
    {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    {O Y Z : SchFT ℂ} {j : O ⟶ Y} {μ : Z ⟶ Y}
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
    {v : V → O.ratPt} (B : Window J.source J.target X O.ratPt)
    (hf : IsCoveringMap f) (h : J.Laws f L)

def AtlasArc (j : O ⟶ Y) (c : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ (r : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured r))
    (hs₀ : 0 < s) (hsR : s < r),
    (∀ z ∈ punctured r, (j.pt (l z)).val = μ.hom.pt (c.p z)) ∧
      B.FixedLoop hf h (.mk (transverseCircle hl hs₀ hsR))

theorem atlasArc_iff [ConnectedSpace O.X] (hv : IsCoveringMap v) (A : B.Comparison f L v)
    (o : O.ratPt) (c : Arc μ (Set.range j.hom)ᶜ) :
    AtlasArc B hf h j c ↔ FixedArc j o hv c := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  constructor
  · rintro ⟨r,l,s,hl,hs,hsR,hp,fix⟩
    let p := PathConnectedSpace.somePath o (l s)
    exact ⟨r,l,s,hl,hs,hsR,p,hp,(Window.monodromy_change hv p _).mpr
      ((B.fixedLoop_iff hf h hv A _).mp fix)⟩
  · rintro ⟨r,l,s,hl,hs,hsR,p,hp,fix⟩
    exact ⟨r,l,s,hl,hs,hsR,hp,(B.fixedLoop_iff hf h hv A _).mpr
      ((Window.monodromy_change hv p _).mp fix)⟩

#print axioms atlasArc_iff
end Positive.Active
end
