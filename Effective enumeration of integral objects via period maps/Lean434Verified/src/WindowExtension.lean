import WindowFinite
import WindowContinuity
import CompatibleWindow

/-! # Extending finite realizations from the original frame system

An equivariant comparison for the original system suffices. The proof
constructs every finite comparison from one based frame, then algebraizes
its restriction. The domain of the window is allowed to be disconnected. -/
noncomputable section
open Q478.Cover Set Topology
namespace Positive.PathGeneration.Window.Comparison
open TransportAdapter LocalSystem
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

/-- The reduced system descends, compatibly with all arrows, from the
basepoint formula for the foreground cover. -/
def finiteComparison {X R U V E B Y Z G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] [Group G] [LocallyPathConnectedSpace U]
    [PathConnectedSpace V] {s t : R → X} {e : X → R} {m : Composition s t}
    {f : E → X} {L : R → E → E} {a : G → E → E} {b : E} {π : B → X} {l : R → B → B}
    {g : Y → V} {p : Z → V} {W : Window s t U V} {x : V}
    (D : Deck f a) (he : Equivariant f a s L) (hf : IsCoveringMap f)
    (h : ActionLaws s t e m f L) (hg : IsCoveringMap g) (A : W.Comparison f L g)
    (C : Chains f s L b) {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l) {hp : IsCoveringMap p}
    (u : W.base ⁻¹' {x}) (P : BasedFrame hp (A.restriction D he hf h hg C u) q) :
    W.Comparison π l p := by
  let paths := PathConnectedSpace.somePath x
  exact ⟨A.finiteFiber D he hf h hg C F u P paths,
    W.comparison_continuous hπ hp _ (A.finiteFiber_path D he hf h hg C F hπ k u P paths),
    A.finiteFiber_arrow D he hf h hg C F hπ k u P paths⟩

#print axioms finiteComparison
end Positive.PathGeneration.Window.Comparison

open AlgebraicGeometry CategoryTheory Bridge434.Cech OAI.NumberTheory.Transcendence
namespace Positive.Active
open PathGeneration PathGeneration.LocalSystem TransportAdapter
set_option maxHeartbeats 8500000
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
  [IsAffine R.U] (hn : ∀ z : R.U, IsDomain (R.U.Os z) ∧ IsIntegrallyClosed (R.U.Os z))
  (hsurj : Function.Surjective f)
  (hsat : ∀ A : Set J.obj.ratPt, IsClopen A → (∀ r, J.source r ∈ A ↔ J.target r ∈ A) →
    A.Nonempty → A = univ)

omit [IsAffine R.U] in
include F he hf h hsurj hsat in
/-- The chains and finite generation belong to the original cover. -/
theorem chains_and_fg (b : E) :
    Nonempty (Chains f J.source L b) ∧ (F.loopGroup he b).FG := by
  have := ret_ratPt_locallyPathConnected J.obj
  have hc : Continuous (fun z : {z : J.arr.ratPt × E // f z.2 = J.source z.1} =>
      L z.val.1 z.val.2) := h.continuous.comp (continuous_subtype_val.subtype_mk
        (fun z => z.property.symm))
  choose w hw hr using F.reachable_over he hf hsurj
    (fun r z hz => h.target r z hz.symm) hsat b
  exact ⟨⟨⟨w,hw,hr⟩⟩,F.ret_loopGroup_fg (T := J.arr) he hf hsurj (J.src.continuous_pt _) hc b⟩

include hn hsurj hsat in
/-- Every algebraic realization of the regular quotient action spreads to
an étale cover of the normalization along the given comparison window. -/
theorem spreads_of_system [ConnectedSpace O.X]
    (d : N ⟶ J.obj) (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt)
    {q : FiniteImage (F.loopGroup he b)} {A : SchFT ℂ} {π : A ⟶ O}
    (real : Realizes (Δ.restriction F he hf h hv C x) q π) : Spreads u g π := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := B.locallyPathConnectedSpace
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let : TopologicalSpace G := ⊥
  let : DiscreteTopology G := ⟨rfl⟩
  let : TopologicalSpace q.carrier := ⊥
  let : DiscreteTopology q.carrier := ⟨rfl⟩
  have hc : Continuous (fun z : {z : J.arr.ratPt × E // f z.2 = J.source z.1} =>
      L z.val.1 z.val.2) := h.continuous.comp (continuous_subtype_val.subtype_mk
        (fun z => z.property.symm))
  obtain ⟨M⟩ := J.action_of_ret h (F.ret_model_of_image (src := J.src) (tgt := J.tgt)
    he hn hf hsurj (fun r z hz => h.target r z hz.symm) hc hsat b q)
  obtain ⟨hfin,het,_,hp,⟨P⟩⟩ := real
  let A' := Δ.finiteComparison F he hf h hv C M.frame M.covering M.laws x P
  obtain ⟨V,r,hf',he',e,heq⟩ := M.analytic_of_local u g π d A' loc
  exact Spreads.of_analytic u g r π e heq

include hn hsurj hsat in
theorem extends_of_system [ConnectedSpace O.X]
    [Smooth O.π] [IsOpenImmersion u.hom] [Surjective g.hom]
    (hu : Set.range (u ≫ p).hom ⊆ Set.range U.ι)
    (ha : HasAction D ((u ≫ p).hom ≫ a) g.hom)
    (d : N ⟶ J.obj) (loc : B.LocallyLifts (d.pt ∘ u.pt) g.pt) :
    ExtendsOver D p a U (Δ.restriction F he hf h hv C x) := by
  intro q A π real
  have hs := spreads_of_system F he hf h hv Δ C x hn hsurj hsat d loc real
  obtain ⟨w⟩ := hs.whole hu ha
  exact w.branch real

#print axioms chains_and_fg
#print axioms spreads_of_system
#print axioms extends_of_system
end Positive.Active
end
