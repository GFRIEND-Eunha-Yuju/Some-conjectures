import AnalyticSpread
import WindowDescent
import PathWindow

/-! # Restricting the actual finite action model to a coarse window

The two uses of the descended comparison refer to the same action model.
The chart on the normalization may be obtained by arbitrary base change.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.Cover Set Topology
open OAI.NumberTheory.Transcendence
namespace Positive.Active
open PathGeneration PathGeneration.LocalSystem TransportAdapter
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {S S' : Scheme.{0}} {D : Atlas S} {R : Atlas S'} {J : ComplexAtlas R}
  {W N O T : SchFT ℂ} {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens}
  {u : T ⟶ N} {g : T ⟶ O} {X E Y G : Type} [TopologicalSpace X] [TopologicalSpace E]
  [TopologicalSpace Y] [Group G] {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {act : G → E → E} {b : E} {v : Y → O.ratPt} {B : Window J.source J.target X O.ratPt}
  (F : Deck f act) (he : Equivariant f act J.source L) (hf : IsCoveringMap f) (h : J.Laws f L)
  (hv : IsCoveringMap v) (Δ : B.Comparison f L v) (C : Chains f J.source L b)
  {o : O.ratPt} (x : B.base ⁻¹' {o})

/-- The analytic descent determines both the monodromy and the algebraic
pullback over the prescribed open. The two atlas presentations need not agree. -/
theorem compatible_of_window [IsOpenImmersion u.hom] [Surjective g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom)
    (d : N ⟶ J.obj) (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt)
    (desc : ∀ q : FiniteImage (F.loopGroup he b), ∃ (M : J.ActionModel f act L b q)
      (A : SchFT ℂ) (π : A ⟶ O), IsFinite π.hom ∧ Etale π.hom ∧
        Nonempty (B.Comparison M.cover.pt M.act (π.pt : A.ratPt → O.ratPt))) :
    Compatible D p a U (Δ.restriction F he hf h hv C x) := by
  apply compatible_of_spreads hu ha
  intro q
  obtain ⟨M,A,π,hfin,het,⟨P⟩⟩ := desc q
  obtain ⟨V,r,hf',he',e,heq⟩ := M.analytic_of_local u g π d P loc
  exact ⟨A,π,M.realizes F he hf h hv Δ C P x,Spreads.of_analytic u g r π e heq⟩

#print axioms compatible_of_window
end Positive.Active
end
