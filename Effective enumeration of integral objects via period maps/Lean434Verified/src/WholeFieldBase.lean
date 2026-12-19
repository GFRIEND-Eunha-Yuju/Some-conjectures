import WholeBaseOpen
import WholePartrec
import FiniteShrink

/-! # Projective modifications and arrow maps over a common extension

The chart in a certificate lives over the finite extension, *before* the
geometric base change. No flatness is required of the modification. -/
open AlgebraicGeometry CategoryTheory Limits Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Spectral
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false
variable {X Y S B : Scheme.{0}}

/-- A dense open in a Noetherian scheme stays dense after flat base change.
The morphism need not be locally of finite presentation (e.g. Qbar/F). -/
theorem dense_open_flat (f : X ⟶ Y) [Flat f] [AlgebraicGeometry.IsNoetherian Y]
    (U : Y.Opens) (hd : Dense (U : Set Y)) : Dense (f ⁻¹ᵁ U : Set X) := by
  apply (dense_iff_closure_eq.mpr (genericPoints.closure (α := X))).mono
  intro x hx
  have hx' := Scheme.isMax_iff_generic.mpr hx
  have hm : IsMax (f x) := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := Flat.generalizingMap f hy
    exact Specializes.map (hx' hz) f.continuous
  have : SpectralSpace Y := ⟨⟩
  have : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (U : Set Y))
  have : SpectralSpace U.toScheme := ⟨⟩
  have hr := hd (f x)
  rw [← U.range_ι] at hr
  obtain ⟨z,hz,hs⟩ := (isPatchClosed_range U.ι.isSpectralMap).mem_closure_iff.mp hr
  rw [U.range_ι] at hz
  change f x ∈ (U : Set Y)
  exact (hs.antisymm (hm hs)).eq ▸ hz

/-- Transport an arrow lift preserving the target map across a cartesian
square. The same proof applies to a stack chart with nontrivial stabilizers. -/
theorem transport_open_arrows {R A W : Scheme.{0}} (t s : R ⟶ A)
    {w : X ⟶ Y} {l : X ⟶ B} {d : Y ⟶ S} {φ : B ⟶ S}
    (sq : IsPullback w l d φ) (a : Y ⟶ A) (g : Y ⟶ W) (ρ : W ⟶ S)
    (hg : g ≫ ρ = d) (h : pullback t a ⟶ Y)
    (ha : h ≫ a = pullback.fst t a ≫ s) (he : h ≫ g = pullback.snd t a ≫ g) :
    ∃ k : pullback t (w ≫ a) ⟶ X,
      k ≫ w ≫ a = pullback.fst t (w ≫ a) ≫ s ∧
      k ≫ l = pullback.snd t (w ≫ a) ≫ l ∧
      k ≫ w ≫ g = pullback.snd t (w ≫ a) ≫ w ≫ g := by
  let u := pullback.fst t (w ≫ a)
  let v := pullback.snd t (w ≫ a)
  have hv : u ≫ t = (v ≫ w) ≫ a := by rw [Category.assoc]; exact pullback.condition
  let j := pullback.lift u (v ≫ w) hv
  have eqg : (j ≫ h) ≫ g = v ≫ w ≫ g := by
    rw [Category.assoc,he,← Category.assoc,pullback.lift_snd,Category.assoc]
  have eq : (j ≫ h) ≫ d = (v ≫ l) ≫ φ := by
    rw [← hg,← Category.assoc,eqg,Category.assoc,Category.assoc,hg,sq.w,Category.assoc]
  refine ⟨sq.lift _ _ eq,?_,sq.lift_snd _ _ eq,?_⟩
  · rw [← Category.assoc,sq.lift_fst,Category.assoc,ha,← Category.assoc,pullback.lift_fst]
  · rw [← Category.assoc,sq.lift_fst]; exact eqg

#print axioms dense_open_flat
#print axioms transport_open_arrows
end
end Positive.Whole
