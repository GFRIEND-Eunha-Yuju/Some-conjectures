import PathLocalSystem
import PositiveResolveRETFixedSFT

/-!
# Frames on a descended cover of a coarse window

A comparison identifies the fibre over a window point with the atlas fibre
at any lift. The transition between such choices along a path is computed in
the original loop group. Its reduction gives the change of coordinates on
all sheets of the given descent, including sheets in different components.
-/

noncomputable section
open Q478.Cover Set Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence

namespace Positive.PathGeneration
open TransportAdapter LocalSystem
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {X R U V E B Y Z G : Type} [TopologicalSpace X] [TopologicalSpace R]
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace Y] [TopologicalSpace Z] [Group G]
    {s t : R → X} {e : X → R} {m : Composition s t} {f : E → X} {L : R → E → E}
    {a : G → E → E} {b : E} {π : B → X} {l : R → B → B} {g : Y → V} {p : Z → V}

namespace Window
section Transport
variable {W : Window s t U V} {x y z : V} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C C' C'' : Chains f s L b)

/-- Travel in the starting chains, then use the endpoint chains to close. -/
def transition (W : Window s t U V) (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y})
    (r : Path.Homotopic.Quotient x y) : D.loopGroup he b :=
  C.change C' D he (W.obj v.val) * C.label D he hf h (W.travel u v r)

namespace Comparison

include A hg in
/-- Intermediate chains and lifts cancel before passage to a finite quotient. -/
theorem transition_trans (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y}) (w : W.base ⁻¹' {z})
    (r : Path.Homotopic.Quotient x y) (r' : Path.Homotopic.Quotient y z) :
    W.transition D he hf h C C'' u w (r.trans r') =
      W.transition D he hf h C' C'' v w r' * W.transition D he hf h C C' u v r := by
  have eq := label_unique D he hf h hg A C _ (W.travel_spec u w (r.trans r'))
    ((W.travel_spec u v r).comp (W.travel_spec v w r'))
  unfold transition
  rw [eq,C.label_trans D he hf h,← mul_assoc _ (C.change C' D he _) _,
    mul_assoc (C'.change C'' D he _),C.label_rechain D he hf h C',
    ← mul_assoc (C'.change C'' D he _),C.change_trans,mul_assoc]

theorem transition_loop (u : W.base ⁻¹' {x}) (γ : FundamentalGroup V x) :
    W.transition D he hf h C C u u γ.toPath = A.restriction D he hf h hg C u γ := by
  have hc : C.change C D he (W.obj u.val) = 1 := mul_eq_right.mp (C.change_trans C D he C _)
  rw [transition,hc,one_mul]
  rfl

/-- Rebasing the representation and changing both chart and chains are
intertwined by the same multiplier that transports the sheet coordinates. -/
theorem restriction_along (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y}) (r : Path x y)
    (γ : FundamentalGroup V y) :
    A.restriction D he hf h hg C' v γ * W.transition D he hf h C C' u v (.mk r) =
      W.transition D he hf h C C' u v (.mk r) * A.restriction D he hf h hg C u
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm γ) := by
  let δ := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm γ
  have eq : δ.toPath.trans (.mk r) = (Path.Homotopic.Quotient.mk r).trans γ.toPath := by
    let d := Path.Homotopic.Quotient.mk r
    change (d.trans (γ.toPath.trans d.symm)).trans d = d.trans γ.toPath
    simp only [Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [← A.transition_loop D he hf h hg C' v γ,← A.transition_loop D he hf h hg C u δ,
    ← A.transition_trans D he hf h hg C C' C' u v v,← A.transition_trans D he hf h hg C C C' u u v,eq]

variable {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l) (P : W.Comparison π l p)
    (hp : IsCoveringMap p)

/-- The actual sheets over the window point, with the restricted action. -/
def basedFrame (u : W.base ⁻¹' {x}) : BasedFrame hp (A.restriction D he hf h hg C u) q :=
  ⟨P.sheets D he C F u,A.monodromy D he hf h hg C F hπ k P hp u⟩

omit [TopologicalSpace R] in
include D he C F P in
/-- The identity sheet over a lift witnesses surjectivity at every point. -/
theorem sheets_surjective : Function.Surjective p := by
  intro x
  obtain ⟨u,hu⟩ := W.onto x
  let z := P.sheets D he C F (x := x) ⟨u,hu⟩ 1
  exact ⟨z.val,z.property⟩

include hπ k in
/-- Parallel transport is the reduced transition, for arbitrary endpoints. -/
theorem sheets_transport (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y})
    (r : Path.Homotopic.Quotient x y) (c : q.carrier) :
    hp.monodromy r (P.sheets D he C F u c) =
      P.sheets D he C' F v (q.map (W.transition D he hf h C C' u v r) * c) := by
  rw [transition,map_mul q.map,mul_assoc,← P.sheets_change D he C C' F]
  have H := (W.travel_spec u v r).apply P hπ k hp (P.sheets D he C F u c)
  apply (P.over v).injective
  rw [← H]
  simp only [sheets,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact C.follow_coords D he hf h F hπ k _ _

/-- The two based frames agree after transport and the indicated translation. -/
theorem basedFrame_along (u : W.base ⁻¹' {x}) (v : W.base ⁻¹' {y}) (r : Path x y)
    (c : q.carrier) :
    (A.basedFrame D he hf h hg C F hπ k P hp u).along r c =
      (A.basedFrame D he hf h hg C' F hπ k P hp v).coord
        (q.map (W.transition D he hf h C C' u v (.mk r)) * c) :=
  P.sheets_transport D he hf h C C' F hπ k hp u v (.mk r) c

end Comparison
end Transport

/-- One point and one lift per path component, even for an empty window. -/
def componentPoint (i : ZerothHomotopy V) := (ZerothHomotopy.mk_surjective i).choose

def componentLift (W : Window s t U V) (i : ZerothHomotopy V) : W.base ⁻¹' {componentPoint i} :=
  ⟨(W.onto (componentPoint i)).choose,(W.onto (componentPoint i)).choose_spec⟩

namespace Comparison
section Algebraic
variable {O H : SchFT ℂ} {o : O.ratPt} {ρ : H ⟶ O} {W : Window s t U O.ratPt}
    {g : Y → O.ratPt} (D : Deck f a) (he : Equivariant f a s L)
    (hf : IsCoveringMap f) (h : ActionLaws s t e m f L) (hg : IsCoveringMap g)
    (A : W.Comparison f L g) (C : Chains f s L b)
    {q : FiniteImage (D.loopGroup he b)} (F : SheetFrame f s a L b q π l)
    (hπ : IsCoveringMap π) (k : ActionLaws s t e m π l)
    (P : W.Comparison π l (ρ.pt : H.ratPt → O.ratPt))

include F hπ k P in
/-- A finite étale descent realizes the restriction at each lift. The model
and its canonical analytic covering are fixed throughout. -/
theorem realizes [IsFinite ρ.hom] [Etale ρ.hom] (u : W.base ⁻¹' {o}) :
    Realizes (A.restriction D he hf h hg C u) q ρ := by
  have surj : Surjective ρ.hom := resolve_surjective ρ (s := Sp.pt (RingHom.id ℂ))
    (P.sheets_surjective D he C F)
  exact ⟨inferInstance,inferInstance,surj,ρ.finCovering_pt.covering,
    ⟨A.basedFrame D he hf h hg C F hπ k P ρ.finCovering_pt.covering u⟩⟩

section Boundary
open Active OAI.NumberTheory.Vojta.Geometry
variable {S : SchFT ℂ} {j : O ⟶ S} [IsOpenImmersion j.hom] {ι : Type} [Fintype ι]
    {I : ι → S.X.IdealSheafData} (hs : S.π.SNC I)
    (hj : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)

/-- The single family of unreduced words for all components of the window.
It is defined before the finite quotient or its descent has been chosen. -/
def componentGenerators (d : Σ i : ZerothHomotopy O.ratPt, Tuples hs hj (componentPoint i))
    (j : Fin d.2.val.1) : D.loopGroup he b :=
  generators hs hj (A.restriction D he hf h hg C (W.componentLift d.1)) d.2 j

omit [Fintype ι] in
theorem componentGenerators_commute (d : Σ i : ZerothHomotopy O.ratPt, Tuples hs hj (componentPoint i))
    (j k : Fin d.2.val.1) :
    Commute (A.componentGenerators D he hf h hg C hs hj d j)
      (A.componentGenerators D he hf h hg C hs hj d k) :=
  generators_commute hs hj (A.restriction D he hf h hg C (W.componentLift d.1)) d.2 j k

omit [Fintype ι] in
/-- The bounded conjugacy classes can be checked component by component on
base loops. Only the number of components has to be summed over here. -/
theorem component_classes (n : ℕ) (hc : ∀ i : ZerothHomotopy O.ratPt,
    (classes (fun d : Tuples hs hj (componentPoint i) => d.val.2) n).Finite) :
    (classes (A.componentGenerators D he hf h hg C hs hj) n).Finite := by
  have := ret_finite_components O
  let σ := fun i => A.restriction D he hf h hg C (W.componentLift i)
  have H : (⋃ i, classes (generators hs hj (σ i)) n).Finite :=
    Set.finite_iUnion fun i => classes_map (σ i) (hc i)
  apply H.subset
  rintro _ ⟨⟨⟨i,d⟩,t⟩,rfl⟩
  exact Set.mem_iUnion.mpr ⟨i,⟨d,t⟩,rfl⟩

include F hπ k P in
/-- Mark every SNC slice on the given descent. The connecting path starts
in the component of its torus, so the window need not be connected. -/
theorem component_markings [IsFinite ρ.hom] [Etale ρ.hom] :
    Markings hs hj ρ (A.componentGenerators D he hf h hg C hs hj) q := by
  intro Z μ arc
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active arc.center I)
  let T := slice hs hj arc e.symm
  let x := normalTorus T.cont (inner n T.pos).property 1
  let i := ZerothHomotopy.mk x
  have hx : Joined (componentPoint i) x := Quotient.exact (ZerothHomotopy.mk_surjective i).choose_spec
  let B := A.basedFrame D he hf h hg C F hπ k P ρ.finCovering_pt.covering (W.componentLift i)
  obtain ⟨d,e',hd⟩ := marked_of_path hs hj B arc e.symm (inner n T.pos).property hx.somePath
  exact ⟨⟨i,d⟩,e',hd⟩

end Boundary
end Algebraic
end Comparison
end Window

namespace ComplexAtlas.ActionModel
variable {S : Scheme.{0}} {A : Atlas S} {J : ComplexAtlas A}
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {O H : SchFT ℂ} {ρ : H ⟶ O}
    {W : Window J.source J.target U O.ratPt} {g : Y → O.ratPt}
    (D : Deck f a) (he : Equivariant f a J.source L) (hf : IsCoveringMap f) (h : J.Laws f L)
    (hg : IsCoveringMap g) (Δ : W.Comparison f L g) (C : Chains f J.source L b)
    {q : FiniteImage (D.loopGroup he b)} (N : J.ActionModel f a L b q)

/-- Use the action model from `ret_window_action` on any of its finite étale descents. -/
theorem realizes [IsFinite ρ.hom] [Etale ρ.hom]
    (P : W.Comparison N.cover.pt N.act (ρ.pt : H.ratPt → O.ratPt))
    {o : O.ratPt} (u : W.base ⁻¹' {o}) : Realizes (Δ.restriction D he hf h hg C u) q ρ :=
  Δ.realizes D he hf h hg C N.frame N.covering N.laws P u

end ComplexAtlas.ActionModel

#print axioms Window.Comparison.transition_trans
#print axioms Window.Comparison.transition_loop
#print axioms Window.Comparison.restriction_along
#print axioms Window.Comparison.basedFrame
#print axioms Window.Comparison.sheets_surjective
#print axioms Window.Comparison.sheets_transport
#print axioms Window.Comparison.basedFrame_along
#print axioms Window.Comparison.realizes
#print axioms Window.Comparison.componentGenerators_commute
#print axioms Window.Comparison.component_classes
#print axioms Window.Comparison.component_markings
#print axioms ComplexAtlas.ActionModel.realizes

end Positive.PathGeneration
end
