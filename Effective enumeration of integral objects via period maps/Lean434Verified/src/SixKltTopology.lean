import SixExceptionalStep
import ResolutionTransfer

/-!
# §6. One comparison point per connected component of the base

A closed map with connected fibres and locally path connected source transports
fundamental group tests between any two points above the same base component.
We use the injective part of the comparison, not a proof of it from klt.

For the specific covering of horizontal germs one can do less: the kernel need
only fix one germ per component. This second criterion gives descent, not
vanishing of all fibre loops. Neither argument uses conical neighbourhoods.
-/

noncomputable section
open Set Topology Filter Q478.Res Q478.Res.Glue
namespace Positive.TheoremSix
namespace KltTopology

variable {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]
    {y₀ y : Y} {q : E → Y}

/-- Lift membership in a common base component to a path upstairs. There is no
local connectedness hypothesis on the target, nor do we lift a prescribed path. -/
theorem joined_over_component [LocallyPathConnectedSpace Y] {f : Y → X}
    (hf : IsClosedMap f) (hc : ∀ x, IsConnected (f ⁻¹' {x}))
    (he : ConnectedComponents.mk (f y₀) = ConnectedComponents.mk (f y)) : Joined y₀ y := by
  have h := connected_resolution_preimage f (connectedComponent (f y)) hf
    isConnected_connectedComponent (fun x _ ↦ hc x)
  have hy : y ∈ connectedComponent y₀ := h.isPreconnected.subset_connectedComponent
    (ConnectedComponents.coe_eq_coe'.mp he) mem_connectedComponent
  have path := isOpen_connectedComponent.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponent (x := y₀))
  exact (path.joinedIn y₀ mem_connectedComponent y hy).joined

/-- Conjugating a loop back to the comparison point preserves membership in the kernel. -/
private theorem ker_back (f : C(Y, X)) (r : Path y₀ y) (γ : FundamentalGroup Y y)
    (h : FundamentalGroup.map f y γ = 1) :
    FundamentalGroup.map f y₀ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm γ) = 1 := by
  let a := Path.Homotopic.Quotient.mk r
  have mt {u v w : Y} (p : Path.Homotopic.Quotient u v) (s : Path.Homotopic.Quotient v w) :
      (p.trans s).map f = (p.map f).trans (s.map f) :=
    (FundamentalGroupoid.map f).map_comp (X := ⟨u⟩) (Y := ⟨v⟩) (Z := ⟨w⟩) p s
  change γ.toPath.map f = .refl (f y) at h
  change (a.trans (γ.toPath.trans a.symm)).map f = .refl (f y₀)
  rw [mt, mt, h, Path.Homotopic.Quotient.refl_trans]
  exact (a.map f).trans_symm

/-- A single pointed comparison suffices at every point above that base component. -/
theorem injective_over_component [LocallyPathConnectedSpace Y] (f : C(Y, X))
    (hf : IsClosedMap f) (hc : ∀ x, IsConnected (f ⁻¹' {x}))
    (he : ConnectedComponents.mk (f y₀) = ConnectedComponents.mk (f y))
    (hi : Function.Injective (FundamentalGroup.map f y₀)) :
    Function.Injective (FundamentalGroup.map f y) := by
  obtain ⟨r⟩ := joined_over_component hf hc he
  rw [injective_iff_map_eq_one] at hi ⊢
  intro γ h
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm.injective
  rw [map_one]
  exact hi _ (ker_back f r γ h)

/-- Only the action of the kernel on the *chosen* point of this covering is tested. -/
def KernelFixes (f : C(Y, X)) (hq : IsCoveringMap q) (z : ↥(q ⁻¹' {y})) : Prop :=
  ∀ γ : FundamentalGroup Y y, FundamentalGroup.map f y γ = 1 → hq.monodromy γ.toPath z = z

/-- Injectivity implies the pointed criterion for every choice of initial sheet. -/
theorem kernelFixes_of_injective (f : C(Y, X)) (hq : IsCoveringMap q) (z : ↥(q ⁻¹' {y}))
    (hi : Function.Injective (FundamentalGroup.map f y)) : KernelFixes f hq z := by
  intro γ h
  rw [injective_iff_map_eq_one] at hi
  rw [hi γ h]
  exact congrFun hq.monodromy_refl z

/-- The transported point has the same kernel property, even for nonregular coverings. -/
theorem KernelFixes.transport {f : C(Y, X)} {hq : IsCoveringMap q} {z : ↥(q ⁻¹' {y₀})}
    (hz : KernelFixes f hq z) (r : Path y₀ y) :
    KernelFixes f hq (hq.monodromy (.mk r) z) := by
  intro γ h
  let a := Path.Homotopic.Quotient.mk r
  have e := hz _ (ker_back f r γ h)
  change hq.monodromy (a.trans (γ.toPath.trans a.symm)) z = z at e
  rw [hq.monodromy_trans_apply, hq.monodromy_trans_apply] at e
  apply (hq.monodromy_bijective a.symm).injective
  rw [e, ← hq.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm,
    hq.monodromy_refl]
  rfl

/-- Fibre loops lie in the kernel without any injectivity assumption. -/
theorem fibre_map_eq_one (f : C(Y, X)) {x : X} (a : ↥(f ⁻¹' {x}))
    (γ : FundamentalGroup ↥(f ⁻¹' {x}) a) :
    FundamentalGroup.map f a.val (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(f ⁻¹' {x}), Y)) a γ) = 1 := by
  let S : Set X := {x}
  let j : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : C(↥(f ⁻¹' S), S) := ⟨S.restrictPreimage f, f.continuous.restrictPreimage⟩
  let i : C(↥(f ⁻¹' S), Y) := ⟨Subtype.val, continuous_subtype_val⟩
  have hg : γ.toPath.map g = .refl (g a) := Subsingleton.elim (FundamentalGroup.map g a γ) 1
  change (γ.toPath.map i).map f = .refl (f a.val)
  rw [← Path.Homotopic.Quotient.map_comp]
  change γ.toPath.map (j.comp g) = .refl (f a.val)
  rw [Path.Homotopic.Quotient.map_comp, hg]
  rfl

/-- Feed the kernel action test to the based covering-space lifting criterion. -/
theorem KernelFixes.fibre_range_le {f : C(Y, X)} {hq : IsCoveringMap q} {x : X}
    {a : ↥(f ⁻¹' {x})} {z : ↥(q ⁻¹' {a.val})} (hz : KernelFixes f hq z) :
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(f ⁻¹' {x}), Y)) a).range ≤
      (FundamentalGroup.mapOfEq ⟨q, hq.continuous⟩ (show q z.val = a.val from z.property)).range := by
  rintro _ ⟨γ, rfl⟩
  let β := FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(f ⁻¹' {x}), Y)) a γ
  have e : q z.val = a.val := z.property
  obtain ⟨δ, hδ⟩ := (Q478.Cover.BoundaryInertia.closedLift_iff hq β z).mpr
    (hz _ (fibre_map_eq_one f a γ))
  refine ⟨FundamentalGroup.fromPath δ, ?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change (δ.map ⟨q, hq.continuous⟩).cast e.symm e.symm = β.toPath
  change δ.map ⟨q, hq.continuous⟩ = β.toPath.cast e e at hδ
  rw [hδ, Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl]

/-- One point upstairs over each component downstairs, not one point per fibre. -/
def ComponentInjective (f : C(Y, X)) : Prop :=
  ∀ c : ConnectedComponents X, ∃ y : Y, ConnectedComponents.mk (f y) = c ∧
    Function.Injective (FundamentalGroup.map f y)

/-- On a connected atlas the comparison can be taken at any one basepoint. -/
theorem componentInjective_of_one [PreconnectedSpace X] (f : C(Y, X)) (y : Y)
    (hi : Function.Injective (FundamentalGroup.map f y)) : ComponentInjective f :=
  fun _ ↦ ⟨y, Subsingleton.elim _ _, hi⟩

/-- Kill all fibre loops, including those far from the original comparison point. -/
theorem ComponentInjective.fibre_loops [LocallyPathConnectedSpace Y] {f : C(Y, X)}
    (hi : ComponentInjective f) (hf : IsClosedMap f) (hc : ∀ x, IsConnected (f ⁻¹' {x}))
    (x : X) : VanishingLoops (f ⁻¹' {x}) := by
  obtain ⟨y, hy⟩ := (hc x).nonempty
  obtain ⟨_, he, hn⟩ := hi (ConnectedComponents.mk (f y))
  exact vanishing_of_injective f ⟨y, hy⟩ (injective_over_component f hf hc he hn)

/-- One point of the given covering per component of the base. -/
def ComponentFixed (f : C(Y, X)) (hq : IsCoveringMap q) : Prop :=
  ∀ c : ConnectedComponents X, ∃ y : Y, ConnectedComponents.mk (f y) = c ∧
    ∃ z : ↥(q ⁻¹' {y}), KernelFixes f hq z

/-- A kernel-fixed point on one sheet per base component suffices everywhere. -/
theorem ComponentFixed.exists_fixed_at [LocallyPathConnectedSpace Y] {f : C(Y, X)}
    {hq : IsCoveringMap q} (h : ComponentFixed f hq) (hf : IsClosedMap f)
    (hc : ∀ x, IsConnected (f ⁻¹' {x})) (a : Y) :
    ∃ z : ↥(q ⁻¹' {a}), KernelFixes f hq z := by
  obtain ⟨_, e, z, hz⟩ := h (ConnectedComponents.mk (f a))
  obtain ⟨r⟩ := joined_over_component hf hc e
  exact ⟨_, hz.transport r⟩

/-- The entire inverse image, not just a larger open containing it, is path
connected and splits all coverings. Local simple connectivity is only used
upstairs, where the endpoint covering is defined. -/
theorem saturated_neighbourhood {B T : Type} [TopologicalSpace B] [TopologicalSpace T]
    [T2Space T] [LocallyPathConnectedSpace T]
    (sc : ∀ t : T, ∃ U : Set T, IsOpen U ∧ t ∈ U ∧ SimplyConnectedSpace U)
    {p : T → B} (hp : IsProperMap p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    {x : B} [LocallyPathConnectedSpace ↥(p ⁻¹' {x})] (hz : VanishingLoops (p ⁻¹' {x}))
    {N : Set B} (hn : N ∈ 𝓝 x) :
    ∃ U : Set B, IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected U ∧
      IsPathConnected (p ⁻¹' U) ∧ VanishingLoops (p ⁻¹' U) ∧ SplitsCovers (p ⁻¹' U) := by
  let K := p ⁻¹' {x}
  let : ConnectedSpace K := isConnected_iff_connectedSpace.mp (hc x)
  let : PathConnectedSpace K := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨a, ha⟩ := hz
  let i : C(K, T) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s, cs, es⟩ := lift_endpoints i a ha
  obtain ⟨W, hw, sub, t, ct, et, _⟩ := Positive.ResolutionGerms.extend_section
    (endpoint_covering sc (i a)).isLocalHomeomorph (hp.isCompact_preimage isCompact_singleton)
    (hc x).nonempty ⟨s, cs⟩ es
  obtain ⟨D, hd, hx, hD⟩ := shrink_under_closed_map hp.isClosedMap hw sub
  -- Pass to a component downstairs so that the neighbourhood stays saturated.
  have sur : Function.Surjective p := fun b ↦ (hc b).nonempty
  let : LocallyPathConnectedSpace B :=
    (hp.isClosedMap.isQuotientMap hp.continuous sur).locallyPathConnectedSpace
  let U := connectedComponentIn (D ∩ interior N) x
  have hu : IsOpen U := (hd.inter isOpen_interior).connectedComponentIn
  have hxu : x ∈ U := mem_connectedComponentIn ⟨hx, mem_interior_iff_mem_nhds.mpr hn⟩
  have hcu : IsConnected U := ⟨⟨x, hxu⟩, isPreconnected_connectedComponentIn⟩
  have hsub : U ⊆ D ∩ interior N := connectedComponentIn_subset _ _
  have hco := connected_resolution_preimage p U hp.isClosedMap hcu (fun b _ ↦ hc b)
  have ho := hu.preimage hp.continuous
  have hpc := ho.isConnected_iff_isPathConnected.mp hco
  let := ho.locallyPathConnectedSpace
  let := isPathConnected_iff_pathConnectedSpace.mp hpc
  let j : C(↥(p ⁻¹' U), T) := ⟨Subtype.val, continuous_subtype_val⟩
  have hj (z : ↥(p ⁻¹' U)) : j z ∈ W := hD (hsub z.property).1
  have hv : VanishingLoops (p ⁻¹' U) := ⟨⟨a.val, preimage_mono (singleton_subset_iff.mpr hxu)
      a.property⟩, Endpoint.map_eq_one sc j (t ∘ j) (ct.comp_continuous j.continuous hj)
      (fun z ↦ et _ (hj z)) _⟩
  exact ⟨U, hu, hxu, hsub.trans (inter_subset_right.trans interior_subset),
    hu.isConnected_iff_isPathConnected.mp hcu, hpc, hv, (vanishing_iff_splits sc).mp hv⟩

end KltTopology

open KltTopology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.MumfordTate.H
open Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V}

section Resolution
variable {K : Type} [Field K] {A I : Scheme.{0}} {π : A ⟶ Sp K} {s : (Sp K).pt ℂ}
    {i : I ⟶ A} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ A}
    {period : π.An s → Set (Fil V)}

/-- With connectedness supplied by scalar removal, the original comparison is
exactly a single fundamental group test per component of the reduced atlas.
The forward implication uses the endpoint covering descent from `SixFibreStep`. -/
theorem exceptionalComparison_iff_componentInjective [LocallyOfFiniteType π]
    (hp : P.Resolves i π p) (hd : DenseRange i) {m : ℕ} {e : π.An s → Cn m}
    (he : Continuous e) (hn : ScalarRemovable e (locus i π s)) :
    ExceptionalComparison i hp.over s ↔ ComponentInjective
      (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) := by
  let := smooth_lpc P.π s
  obtain ⟨_, _, proper, sur, _⟩ := analytic_resolution hp s hd
  rw [exceptionalComparison_iff_fibre_loops hp hd]
  constructor
  · intro H c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨y, rfl⟩ := sur x
    exact ⟨y, rfl, resolution_injective_of_fibre_loops hp hd H y⟩
  · intro hi x _
    have hc := resolution_connected hp hd he hn
    exact ⟨hc x, hi.fibre_loops proper.isClosedMap hc x⟩

/-- The saturated neighbourhood used in §6, with no local cone theorem on the
singular space. Smooth charts may have different dimensions on different components. -/
theorem resolution_saturated_neighbourhood [LocallyOfFiniteType π]
    (hp : P.Resolves i π p) (hd : DenseRange i) {m : ℕ} {e : π.An s → Cn m}
    (he : Continuous e) (hn : ScalarRemovable e (locus i π s))
    (hi : ComponentInjective (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)))
    {x : π.An s} {N : Set (π.An s)} (hN : N ∈ 𝓝 x) :
    ∃ U : Set (π.An s), IsOpen U ∧ x ∈ U ∧ U ⊆ N ∧ IsPathConnected U ∧
      IsPathConnected (p.an hp.over ⁻¹' U) ∧ VanishingLoops (p.an hp.over ⁻¹' U) ∧
        SplitsCovers (p.an hp.over ⁻¹' U) := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  let := smooth_lpc P.π s
  have := resolution_fibre_lpc p hp.over x
  have proper := (analytic_resolution hp s hd).2.2.1
  have hc := resolution_connected hp hd he hn
  refine saturated_neighbourhood ?_ proper hc (hi.fibre_loops proper.isClosedMap hc x) hN
  intro y
  obtain ⟨c, hy⟩ := (P.π.smoothAt y.val.support).hasDim_an (x := y)
  let d := c.toOpenPartialHomeomorph
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp (d.open_target.mem_nhds (d.map_source hy))
  have hb := Metric.mem_ball_self (x := d y) hr
  have ct := (convex_ball (d y) r).contractibleSpace ⟨d y, hb⟩
  have := (d.symm.homeomorphOfImageSubsetSource sub rfl).contractibleSpace_iff.mp ct
  exact ⟨_, d.symm.isOpen_image_of_subset_source Metric.isOpen_ball sub,
    ⟨d y, hb, d.left_inv hy⟩, inferInstance⟩

omit [IsOpenImmersion i] in
/-- In the injective case start on an actual local branch, with no assumption
of surjectivity on the fundamental group and no free marking action. -/
theorem componentFixed_of_comparison (hp : P.Resolves i π p)
    (hl : LocalLifts M (period ∘ p.an hp.over))
    (hi : ComponentInjective (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s))) :
    ComponentFixed (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s)) hl.covering := by
  intro c
  obtain ⟨y, hy, hinj⟩ := hi c
  obtain ⟨j, hj, _⟩ := hl.patch y univ_mem
  let d : FlagGerm M (period ∘ p.an hp.over) := LiftGerm.sectionAt _ _ j 1 ⟨y, hj⟩
  exact ⟨y, hy, ⟨d, rfl⟩, kernelFixes_of_injective _ _ _ hinj⟩

/-- Only the covering of horizontal germs matters here. A loop in a fibre may
be nontrivial upstairs; its closed lift through one transported germ suffices. -/
theorem atlasLifts_of_componentFixed [CharZero K] [LocallyOfFiniteType π]
    (hp : P.Resolves i π p) (hd : DenseRange i)
    (hc : ∀ x : π.An s, _root_.IsConnected (p.an hp.over ⁻¹' {x}))
    (hf : ∀ d, (period ⁻¹' {d}).Finite) (hl : LocalLifts M (period ∘ p.an hp.over))
    (h : ComponentFixed (⟨p.an hp.over, p.continuous_an hp.over⟩ : C(P.π.An s, π.An s))
      hl.covering) : AtlasLifts M period := by
  have := hp.projective
  have := IsProjective.isProper p
  have := surjective_of_resolves hp hd
  have := IsQuasiProjective.isSeparated P.π
  let := smooth_lpc P.π s
  have proper := (analytic_resolution hp s hd).2.2.1
  intro x
  have := resolution_fibre_lpc p hp.over x
  obtain ⟨y, hy⟩ := (hc x).nonempty
  let f : C(P.π.An s, π.An s) := ⟨p.an hp.over, p.continuous_an hp.over⟩
  let a : ↥(f ⁻¹' {x}) := ⟨y, hy⟩
  obtain ⟨z, hz⟩ := h.exists_fixed_at proper.isClosedMap hc a.val
  have loops := KernelFixes.fibre_range_le (f := f) (hq := hl.covering) (x := x)
    (a := a) (z := z) hz
  obtain ⟨U, ho, hx, _, B, hb, _⟩ := exists_pointed_period_germ (x := x) (period := period)
    hp.over hl univ_mem
    (fun b _ ↦ (hc b).isPreconnected) (fun D ↦ (hf _).subset inter_subset_right)
    a z.val z.property loops
  exact ⟨U, ho, hx, B, hb⟩

end Resolution

section Application
open Positive.ResolutionArrows Positive.Active Positive.PathGeneration
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (Fil V)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ J.reduced.obj.π)} {p : P.Y ⟶ J.reduced.obj.X}

/-- Return representatives on the original atlas. The normality tests are used
for connected fibres and singular plots, not to infer a fundamental group comparison. -/
theorem representatives_of_componentFixed [IsAffine R.U] (h : Original J period)
    (hd : DenseRange i) (hp : P.Resolves i J.reduced.obj.π p)
    (hl : LocalLifts M ((period ∘ J.objPoints) ∘ p.an hp.over))
    (hfix : ComponentFixed (⟨p.an hp.over, p.continuous_an hp.over⟩ :
      C(P.π.An s₀, J.reduced.obj.ratPt)) hl.covering)
    (hn : ∀ x ∉ Isolated.regular J.reduced, let A := localCompletion (J.reduced.obj.X.Os x.val.support)
                                           IsDomain A ∧ IsIntegrallyClosed A)
    (hs : PointwiseProjections J.reduced) : ∃ L, Represents (J := J) M period L := by
  have : IsSFT J.reduced.obj.π := J.reduced.objFT
  have : LocallyOfFinitePresentation J.reduced.obj.π :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  have : IsAffine (AtlasReduction.atlas R).U := isAffine_of_isAffineHom (AtlasReduction.ι R.U)
  have hi : Smooth (i ≫ J.reduced.obj.π) := by rw [← P.over]; infer_instance
  obtain ⟨_, _, he, hr⟩ := removal_of_pointwise_projections J.reduced hi hd hn hs
  have hc := resolution_connected hp hd he.embed.continuous hr
  exact representatives h (atlasLifts_of_componentFixed hp hd hc h.reduction.finite hl hfix)
    (tests_of_removable he (analytic_resolution hp s₀ hd).2.1 hr)

end Application
end Positive.TheoremSix

#print axioms Positive.TheoremSix.KltTopology.joined_over_component
#print axioms Positive.TheoremSix.KltTopology.injective_over_component
#print axioms Positive.TheoremSix.KltTopology.kernelFixes_of_injective
#print axioms Positive.TheoremSix.KltTopology.KernelFixes.transport
#print axioms Positive.TheoremSix.KltTopology.fibre_map_eq_one
#print axioms Positive.TheoremSix.KltTopology.KernelFixes.fibre_range_le
#print axioms Positive.TheoremSix.KltTopology.componentInjective_of_one
#print axioms Positive.TheoremSix.KltTopology.ComponentInjective.fibre_loops
#print axioms Positive.TheoremSix.KltTopology.ComponentFixed.exists_fixed_at
#print axioms Positive.TheoremSix.KltTopology.saturated_neighbourhood
#print axioms Positive.TheoremSix.resolution_saturated_neighbourhood
#print axioms Positive.TheoremSix.exceptionalComparison_iff_componentInjective
#print axioms Positive.TheoremSix.componentFixed_of_comparison
#print axioms Positive.TheoremSix.atlasLifts_of_componentFixed
#print axioms Positive.TheoremSix.representatives_of_componentFixed
