import PositiveResolveRETLLP
import OAI.NumberTheory.Transcendence.Geo.Resolution.Main
import PositiveResolveRETModel
import PositiveResolveRETFull
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced

open AlgebraicGeometry CategoryTheory Limits Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves
namespace Positive
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

theorem resolveRETModelFull (X : SFT (Sp ℂ)) [IsQuasiProjective X.π]
    {U : Scheme.{0}} (g : U ⟶ X.X) [IsOpenImmersion g] (hs : Smooth (g ≫ X.π))
    (hg : IntegralLLP g) {s : (Sp ℂ).pt ℂ}
    {E : Type} [TopologicalSpace E] [T2Space E] [ConnectedSpace E]
    (f : E → X.pt s) (h : FinCovering f) :
    ∃ (Y : SFT (Sp ℂ)) (r : Y ⟶ X) (j : U ⟶ Y.X)
      (T : SFT (Sp ℂ)) (p : T ⟶ Y) (e : resolvePull r f ≃ₜ T.pt s),
      Smooth Y.π ∧ IsProper r.hom ∧ IntegralLLP r.hom ∧
      IsOpenImmersion j ∧ DenseRange j ∧ j ≫ r.hom = g ∧
      IsPullback j (𝟙 U) r.hom g ∧ IsFinite p.hom ∧ Etale p.hom ∧
      IsProper (p.hom ≫ r.hom) ∧ (∀ z, p.pt (e z) = z.val.1) ∧
      (∀ t, r.pt (p.pt t) = f (e.symm t).val.2) := by
  letI : Resolution := Resolution.assemblyStep
  obtain ⟨Y, r, j, hy, hr, hj, hd, he, hp⟩ := positiveResolveRETModel X g hs
  have := Smooth.isReduced Y.π
  have : IsDominant j := ⟨hd⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant j
  have hl := resolveLLP_of_comp j r.hom (he.symm ▸ hg)
  obtain ⟨T, p, e, ht⟩ := resolveRETFull r hl f h
  exact ⟨Y, r, j, T, p, e, hy, hr, hl, hj, hd, he, hp, ht⟩

#print axioms resolveRETModelFull
end Positive

