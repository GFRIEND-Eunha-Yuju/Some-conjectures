import PathLocalSystem
import PositiveSmoothRETFull
import PositiveResolveRETSigma
import PositiveResolveRETFixedSFT
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize
import Mathlib.Topology.Connected.CardComponents

/-!
# Algebraizing a prescribed finite path action on a smooth complex base

A finite topological cover has finitely many clopen components. Apply smooth
Riemann existence to each one and take their algebraic coproduct. Keeping the
homeomorphism over the base transports the entire path action to the resulting
finite étale map, even when the reduced representation is not transitive.
-/

noncomputable section
open AlgebraicGeometry Q478.Cover
open CategoryTheory hiding ConnectedComponents
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves

namespace Positive.PathGeneration.LocalSystem
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

variable {O : SchFT ℂ} {o : O.ratPt} {G : Type} [Group G]

/-- The support of a complex point identifies the analytic and scheme-theoretic
connected components. Analytic clopens descend, and the image on components
is closed by finiteness and dense by density of complex points. -/
def algebraicComponents (A : SchFT ℂ) : ConnectedComponents A.ratPt ≃ ConnectedComponents A.X := by
  have := ret_ratPt_locallyPathConnected A
  have := ret_finite_components A
  have : Finite (ConnectedComponents A.ratPt) := Finite.of_equiv (ZerothHomotopy A.ratPt)
    connectedComponentsEquivZerothHomotopy.symm
  let s := Sp.pt (RingHom.id ℂ)
  let f : C(A.ratPt,A.X) := A.π.anSupport s
  refine Equiv.ofBijective f.continuous.connectedComponentsMap ⟨?_,?_⟩
  · intro i j hij
    obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe i
    obtain ⟨y,rfl⟩ := ConnectedComponents.surjective_coe j
    rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk] at hij
    obtain ⟨V,hV,h⟩ := A.π.clopen_of_an s (U := connectedComponent y) isClopen_connectedComponent
    change f ⁻¹' V = connectedComponent y at h
    have hy : y ∈ f ⁻¹' V := by rw [h]; exact mem_connectedComponent
    apply ConnectedComponents.coe_eq_coe'.mpr
    rw [← h]
    exact hV.connectedComponent_subset (show f y ∈ V from hy) (ConnectedComponents.coe_eq_coe'.mp hij)
  · intro i
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe i
    have hc := (Set.finite_range f.continuous.connectedComponentsMap).isClosed
    refine closure_minimal ?_ (hc.preimage ConnectedComponents.continuous_coe)
      (A.π.denseRange_anSupport s a)
    rintro _ ⟨x,rfl⟩
    exact ⟨ConnectedComponents.mk x,f.continuous.connectedComponentsMap_mk x⟩

@[simp] theorem algebraicComponents_mk (A : SchFT ℂ) (z : A.ratPt) :
    algebraicComponents A (ConnectedComponents.mk z) = ConnectedComponents.mk z.val.support := rfl

section SmoothBase
variable [Smooth O.π]

/-- Smooth Riemann existence with no connectedness assumption on either space. -/
theorem smooth_finite_covering {E : Type} [TopologicalSpace E] (p : E → O.ratPt)
    (hp : FinCovering p) :
    ∃ (A : SchFT ℂ) (π : A ⟶ O) (e : E ≃ₜ A.ratPt),
      IsFinite π.hom ∧ Etale π.hom ∧ ∀ z, π.pt (e z) = p z := by
  have := ret_ratPt_locallyPathConnected O
  have := Covering.locallyPath hp.covering
  have := Covering.t2Space hp.covering
  have := ret_finite_components O
  have : Finite (ConnectedComponents O.ratPt) := Finite.of_equiv (ZerothHomotopy O.ratPt)
    connectedComponentsEquivZerothHomotopy.symm
  have : Finite (ConnectedComponents E) :=
    hp.covering.isOpenMap.finite_connectedComponents_of_finite_preimage_singleton
      hp.proper.isClosedMap hp.covering.continuous hp.finite_fiber
  let C (i : ConnectedComponents E) := ConnectedComponents.mk ⁻¹' {i}
  have hc (i) : IsClopen (C i) ∧ IsConnected (C i) := by
    obtain ⟨a,rfl⟩ := ConnectedComponents.surjective_coe i
    unfold C
    rw [connectedComponents_preimage_singleton]
    exact ⟨isClopen_connectedComponent, isConnected_connectedComponent⟩
  let d : (Σ i, C i) ≃ₜ E := (Equiv.sigmaFiberEquiv (@ConnectedComponents.mk E _)).toHomeomorphOfContinuousOpen
    (continuous_sigma_iff.mpr fun _ => continuous_subtype_val)
    (isOpenMap_sigma.mpr fun i => (hc i).1.isOpen.isOpenEmbedding_subtypeVal.isOpenMap)
  let f (i) (z : C i) := p z.val
  have alg (i) : ∃ (A : SchFT ℂ) (π : A ⟶ O) (e : C i ≃ₜ A.ratPt),
      IsFinite π.hom ∧ Etale π.hom ∧ ∀ z, π.pt (e z) = f i z := by
    have : ConnectedSpace (C i) := isConnected_iff_connectedSpace.mp (hc i).2
    have h : FinCovering (f i) := hp.comp (.subtype (hc i).1)
    obtain ⟨A,π,e,hf,he,eq⟩ := smoothRETFull (f i) h.proper h.covering.isLocalHomeomorph
    exact ⟨A,π,e,hf,he,congrFun eq⟩
  obtain ⟨A,π,e,hf,he,eq⟩ := resolveRETSigma f alg
  refine ⟨A,π,d.symm.trans e,hf,he,fun z => ?_⟩
  exact (eq (d.symm z)).trans (congrArg p (d.apply_symm_apply z))

/-- An arbitrary finite path action is realized on the actual analytic fibres
of one finite étale morphism. Empty fibres are allowed in this statement. -/
theorem smooth_path_action {F : O.ratPt → Type} [∀ x, Finite (F x)] (T : PathAction F) :
    ∃ (A : SchFT ℂ) (π : A ⟶ O) (_ : IsFinite π.hom) (_ : Etale π.hom),
      Nonempty (T.Iso (Covering.action π.finCovering_pt.covering)) := by
  have := Analytic.CManifold.slc O.ratPt
  obtain ⟨E,t,p,hp,⟨u⟩⟩ := T.exists_finCovering
  obtain ⟨A,π,e,hf,he,eq⟩ := smooth_finite_covering p hp
  exact ⟨A,π,hf,he,⟨u.trans (Covering.isoFiberOver hp.covering π.finCovering_pt.covering e eq)⟩⟩

/-- The base point fixes the regular action of the chosen quotient. On other
components `ofLoops` supplies a trivial action of the same degree. -/
theorem smooth_regular_cover (σ : FundamentalGroup O.ratPt o →* G) (Q : FiniteImage G) :
    ∃ (A : SchFT ℂ) (π : A ⟶ O) (_ : IsFinite π.hom) (_ : Etale π.hom),
      Surjective π.hom ∧ Nonempty (BasedFrame π.finCovering_pt.covering σ Q) ∧
      ∀ y : O.ratPt, Nat.card ((π.pt : A.ratPt → O.ratPt) ⁻¹' {y}) = Nat.card Q.carrier := by
  let ρ := (MulAction.toPermHom Q.carrier Q.carrier).comp (Q.map.comp σ)
  obtain ⟨A,π,hf,he,⟨u⟩⟩ := smooth_path_action (PathAction.ofLoops ρ)
  have surj : Surjective π.hom := resolve_surjective π (s := Sp.pt (RingHom.id ℂ))
    (fun x => ⟨(u.e x 1).val,(u.e x 1).property⟩)
  refine ⟨A,π,hf,he,surj,⟨u.e o,fun γ z => ?_⟩,fun y => Nat.card_congr (u.e y).symm⟩
  have hu := u.commutes γ.toPath z
  rw [PathAction.ofLoops_loop] at hu
  exact hu

/-- The based frame uses the canonical covering map of the finite étale morphism. -/
theorem smooth_based_frame (σ : FundamentalGroup O.ratPt o →* G) (Q : FiniteImage G) :
    ∃ (A : SchFT ℂ) (π : A ⟶ O) (_ : IsFinite π.hom) (_ : Etale π.hom),
      Surjective π.hom ∧ Nonempty (BasedFrame π.finCovering_pt.covering σ Q) := by
  obtain ⟨A,π,hf,he,hs,B,_⟩ := smooth_regular_cover σ Q
  exact ⟨A,π,hf,he,hs,B⟩

end SmoothBase

namespace BasedFrame
section Transport
variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] {p : E → X}
    {hp : IsCoveringMap p} {x y : X} {σ : FundamentalGroup X x →* G} {Q : FiniteImage G}
    (B : BasedFrame hp σ Q)

/-- Transport the whole frame and its representation along one path. -/
def rebase (r : Path x y) : BasedFrame hp
    (σ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.toMonoidHom) Q :=
  ⟨B.along r,B.along_follow r⟩

include B in
/-- All sheets have the same subgroup, including those outside the orbit of `1`. -/
theorem branchProfile : BranchProfile hp (Q.map.comp σ) := by
  let := hp.fundamentalGroupMulAction x
  let φ := Q.map.comp σ
  have st (z : p ⁻¹' {x}) : MulAction.stabilizer (FundamentalGroup X x) z = φ.ker := by
    obtain ⟨c,rfl⟩ := B.coord.surjective z
    ext γ
    change hp.monodromyPerm x γ (B.coord c) = B.coord c ↔ Q.map (σ γ) = 1
    rw [B.follow,B.coord.injective.eq_iff,mul_eq_right]
  refine ⟨st,fun z => ?_,fun z => (range_eq_stabilizer hp z).trans (st z),?_⟩
  · rw [← MulAction.index_stabilizer,st,Subgroup.index_ker]
  · ext γ
    change hp.monodromyPerm x γ = 1 ↔ Q.map (σ γ) = 1
    constructor
    · intro h
      simpa only [h,Equiv.Perm.one_apply,B.coord.injective.eq_iff,mul_one,eq_comm] using
        B.follow γ 1
    · intro h
      apply Equiv.ext
      intro z
      obtain ⟨c,rfl⟩ := B.coord.surjective z
      rw [B.follow,h,one_mul]
      rfl

/-- A pair of sheets belongs to one component exactly when the two labels
lie in the same right coset of the reduced image. -/
theorem same_component_iff [LocallyPathConnectedSpace X] (a b : Q.carrier) :
    ConnectedComponents.mk (B.coord b).val = ConnectedComponents.mk (B.coord a).val ↔
      b * a⁻¹ ∈ (Q.map.comp σ).range := by
  let := hp.fundamentalGroupMulAction x
  change B.coord b ∈ {w : p ⁻¹' {x} | ConnectedComponents.mk w.val =
    ConnectedComponents.mk (B.coord a).val} ↔ _
  rw [← orbit_eq_component hp, MulAction.mem_orbit_iff]
  change (∃ γ, hp.monodromyPerm x γ (B.coord a) = B.coord b) ↔ ∃ γ, Q.map (σ γ) = b * a⁻¹
  simp only [B.follow,B.coord.injective.eq_iff,eq_mul_inv_iff_mul_eq]

include B in
/-- Every component has the same number of sheets at every point. -/
theorem component_degree [LocallyPathConnectedSpace X] [ConnectedSpace X]
    (y : X) (c : ConnectedComponents E) :
    {w : p ⁻¹' {y} | ConnectedComponents.mk w.val = c}.ncard = Nat.card (Q.map.comp σ).range := by
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := X)
  let r := PathConnectedSpace.somePath x y
  let e := (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
  have hr : (Q.map.comp (σ.comp e.toMonoidHom)).range = (Q.map.comp σ).range := by
    ext g
    constructor
    · rintro ⟨γ,rfl⟩
      exact ⟨e γ,rfl⟩
    · rintro ⟨γ,rfl⟩
      exact ⟨e.symm γ,congrArg (Q.map.comp σ) (e.apply_symm_apply γ)⟩
  exact ((B.rebase r).branchProfile.component_degree c).trans (by rw [hr])

end Transport

section Algebraic
variable {A : SchFT ℂ} {π : A ⟶ O} {hp : IsCoveringMap (π.pt : A.ratPt → O.ratPt)}
    {σ : FundamentalGroup O.ratPt o →* G} {Q : FiniteImage G} (B : BasedFrame hp σ Q)

/-- At the base point the algebraic components are detected by right cosets,
even if other components of the base are present. -/
theorem same_algebraic_component_iff (a b : Q.carrier) :
    ConnectedComponents.mk (B.coord b).val.val.support =
      ConnectedComponents.mk (B.coord a).val.val.support ↔ b * a⁻¹ ∈ (Q.map.comp σ).range := by
  have := ret_ratPt_locallyPathConnected O
  rw [← algebraicComponents_mk A,← algebraicComponents_mk A,
    (algebraicComponents A).injective.eq_iff,B.same_component_iff]

variable [ConnectedSpace O.X]
include B

/-- Number of connected components of the scheme upstairs. -/
theorem algebraic_component_count :
    Nat.card (ConnectedComponents A.X) = (Q.map.comp σ).range.index := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  exact (Nat.card_congr (algebraicComponents A).symm).trans
    (B.branchProfile.component_count B.coord).2

/-- Degree over every complex point of each individual scheme component. -/
theorem algebraic_component_degree (y : O.ratPt) (c : ConnectedComponents A.X) :
    {w : (π.pt : A.ratPt → O.ratPt) ⁻¹' {y} | ConnectedComponents.mk w.val.val.support = c}.ncard =
      Nat.card (Q.map.comp σ).range := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  obtain ⟨d,rfl⟩ := (algebraicComponents A).surjective c
  change {w : (π.pt : A.ratPt → O.ratPt) ⁻¹' {y} |
    algebraicComponents A (ConnectedComponents.mk w.val) = algebraicComponents A d}.ncard = _
  simp only [(algebraicComponents A).injective.eq_iff]
  exact B.component_degree y d

/-- Only surjectivity after reduction controls connectedness. -/
theorem connected_iff : ConnectedSpace A.X ↔ Function.Surjective (Q.map.comp σ) := by
  rw [← MonoidHom.range_eq_top,← Subgroup.index_eq_one,← B.algebraic_component_count,
    Nat.card_eq_one_iff_unique]
  constructor
  · intro h
    exact ⟨inferInstance,inferInstance⟩
  · rintro ⟨hc,hn⟩
    have : PreconnectedSpace A.X := preconnectedSpace_iff_connectedComponent.mpr fun a =>
      Set.eq_univ_of_forall fun z => ConnectedComponents.coe_eq_coe'.mp (hc.elim _ _)
    exact ⟨ConnectedComponents.nonempty_iff_nonempty.mp hn⟩

end Algebraic
end BasedFrame

#print axioms BasedFrame.same_algebraic_component_iff
#print axioms BasedFrame.algebraic_component_count
#print axioms BasedFrame.algebraic_component_degree
#print axioms BasedFrame.connected_iff
#print axioms algebraicComponents
#print axioms BasedFrame.same_component_iff
#print axioms BasedFrame.component_degree
#print axioms BasedFrame.rebase
#print axioms BasedFrame.branchProfile
#print axioms smooth_regular_cover
#print axioms smooth_finite_covering
#print axioms smooth_path_action
#print axioms smooth_based_frame
end Positive.PathGeneration.LocalSystem
