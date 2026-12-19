import TestKlt50Smooth
import GenusKltLoops40

/-! # Simultaneous lifting over the full smooth locus

Use the fibre theorem at the particular smooth point, not comparison on X.
The specified isomorphism open need not contain this point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 1800000
namespace Positive.TheoremSix.Klt56
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {X I A : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- Every compatible pair of geometric points above a smooth complex point
has exactly one preimage on the original finite étale detector. -/
theorem smooth_pair (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    [IsProper p] (e : A ⟶ P.Y) [IsFinite e] [Etale e]
    (y : P.Y.pt ℂ) (t : (e ≫ p).normalization.pt ℂ)
    (hy : π.pt (p.pt y) = s₀) (hx : (p.pt y).support ∈ π.smoothLocus)
    (c : (e ≫ p).fromNormalization.pt t = p.pt y) :
    ∃! a : A.pt ℂ, e.pt a = y ∧ (e ≫ p).toNormalization.pt a = t := by
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  have : IsSFT (e ≫ P.π) := ⟨⟩
  let E : SchFT ℂ := ⟨A,e ≫ P.π⟩
  let x : π.An s₀ := ⟨_,hy⟩
  let b : P.π.An s₀ := ⟨y,by rw [← hp.over,Scheme.pt.pt_comp]; exact hy⟩
  obtain ⟨z,ez,uz⟩ := KltFibrePrime.meet_branch hp hd hn (A := E) e rfl x ⟨b,rfl⟩ ⟨t,c⟩
  have ey : e.pt z.val = y := congrArg Subtype.val ez
  refine ⟨z.val,⟨ey,uz⟩,?_⟩
  rintro a ⟨eq,ua⟩
  exact KltDescent.detector_separation hp hd hn (Comparison50.smooth_fibre hp hd x hx).2 e
    (by rw [Scheme.pt.pt_comp,eq]) (eq.trans ey.symm) (ua.trans uz.symm)

#print axioms smooth_pair
end Positive.TheoremSix.Klt56
