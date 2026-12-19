import WindowExtension
import MeridianWord

/-! # Boundary tested on the original frame covering

A projected loop is in the kernel of the restricted representation precisely
when its monodromy fixes every frame. This condition is independent of the
chosen atlas lift, the base frame, and all connecting walks. -/
noncomputable section
open Q478.Cover Set Topology
namespace Positive.PathGeneration.Window.Comparison
open TransportAdapter LocalSystem
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R U V E Y G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace Y]
    [Group G] {s t : R → X} {e : X → R} {m : Composition s t}
    {f : E → X} {L : R → E → E} {a : G → E → E} {b : E}
    {g : Y → V} {W : Window s t U V} {x : V}
    (D : Deck f a) (he : Equivariant f a s L) (hf : IsCoveringMap f)
    (h : ActionLaws s t e m f L) (hg : IsCoveringMap g) (A : W.Comparison f L g)
    (C : Chains f s L b) (u : W.base ⁻¹' {x})

/-- A closed chain acts trivially on the original torsor exactly when
its label is trivial. -/
theorem restriction_eq_one (γ : FundamentalGroup V x) :
    A.restriction D he hf h hg C u γ = 1 ↔ ∀ z, hg.monodromy γ.toPath z = z := by
  let w := W.travel u u γ.toPath
  let t := W.obj u.val
  have eq (y : g ⁻¹' {x}) : w.follow hf h (A.over u y) = A.over u (hg.monodromy γ.toPath y) :=
    (W.travel_spec u u γ.toPath).apply A hf h hg y
  have hs := C.label_spec D he hf h w
  change C.label D he hf h w = 1 ↔ _
  constructor
  · intro e₁ z
    rw [e₁,Subgroup.coe_one,D.one] at hs
    obtain ⟨d,hd⟩ := D.fibre (C.point t).val (A.over u z).val
      ((C.point t).property.trans (A.over u z).property.symm)
    apply (A.over u).injective
    rw [← eq]
    apply Subtype.ext
    exact (w.follow_deck D he hf h (C.point t) (A.over u z) d hd).symm.trans
      ((congrArg (a d) hs).trans hd)
  · intro fix
    obtain ⟨z,hz⟩ := (A.over u).surjective (C.point t)
    have ew : w.follow hf h (C.point t) = C.point t := by rw [← hz,eq,fix]
    apply Subtype.ext
    apply D.free (w.follow hf h (C.point t)).val
    exact hs.trans ((congrArg Subtype.val ew).symm.trans (D.one _).symm)

#print axioms restriction_eq_one
end Positive.PathGeneration.Window.Comparison

open AlgebraicGeometry CategoryTheory Bridge434.Cech OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Vojta.Geometry
open Q478.Cover.BoundaryInertia
namespace Positive.Active
open PathGeneration PathGeneration.LocalSystem TransportAdapter OrderComparison TransverseOrders
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X E Y G : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace Y]
    [Group G] {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R}
    {O Z T : SchFT ℂ} {j : O ⟶ T} {μ : Z ⟶ T} {o : O.ratPt}
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {a : G → E → E} {b : E}
    {v : Y → O.ratPt} {W : Window J.source J.target X O.ratPt}
    (D : Deck f a) (he : Equivariant f a J.source L) (hf : IsCoveringMap f)
    (h : J.Laws f L) (hv : IsCoveringMap v) (A : W.Comparison f L v)
    (C : Chains f J.source L b) (u : W.base ⁻¹' {o})

/-- On the open stratum the transported circle fixes all the original frames.
This test involves only the descended covering, without a choice of group. -/
def FixedArc (j : O ⟶ T) (o : O.ratPt) (hv : IsCoveringMap v)
    (c : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ (r : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured r))
    (hs₀ : 0 < s) (hsR : s < r) (p : Path o (l s)),
    (∀ z ∈ punctured r, (j.pt (l z)).val = μ.hom.pt (c.p z)) ∧
      ∀ z, hv.monodromy ((FundamentalGroup.fundamentalGroupMulEquivOfPath p).symm
        (FundamentalGroup.fromPath (.mk (transverseCircle hl hs₀ hsR)))).toPath z = z

theorem trivial_iff_fixed (c : Arc μ (Set.range j.hom)ᶜ) :
    ArcTrivial j (A.restriction D he hf h hv C u) c ↔ FixedArc j o hv c := by
  constructor
  · rintro ⟨r,l,s,hl,hs,hr,p,eq,hh⟩
    exact ⟨r,l,s,hl,hs,hr,p,eq,(A.restriction_eq_one D he hf h hv C u _).mp
      ((Disc.monodromy_eq_one_iff _ hl hs hr p).mp hh)⟩
  · rintro ⟨r,l,s,hl,hs,hr,p,eq,hh⟩
    exact ⟨r,l,s,hl,hs,hr,p,eq,(Disc.monodromy_eq_one_iff _ hl hs hr p).mpr
      ((A.restriction_eq_one D he hf h hv C u _).mpr hh)⟩

#print axioms trivial_iff_fixed
end Positive.Active
end
