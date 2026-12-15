import PositiveRETContinuation
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.DimensionSmooth

open AlgebraicGeometry CategoryTheory Topology Filter Q478.Hodge
open OAI.NumberTheory.Transcendence.Analytic

namespace Positive
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 5000
set_option backward.isDefEq.respectTransparency false

theorem ret_normal_maps_general (X : SchFT ℂ) [IsQuasiProjective X.π]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {Z : Type*} [TopologicalSpace Z] [Plots Z] [T2Space Z] (hz : LocallyHolSeparated Z)
    {U : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)
    {f g : X.ratPt → Z} (hf : ∀ x ∈ U, HolAt f x) (hg : ∀ x ∈ U, HolAt g x)
    {x : X.ratPt} (hx : x ∈ U) (he : f =ᶠ[𝓝 x] g) : Set.EqOn f g U := by
  have : AlgebraicGeometry.IsNoetherian X.X := {}
  have := AlgebraicGeometry.IsNoetherian.noetherianSpace (X := X.X)
  have hd (z : X.X) := (hn z).1
  have hi := Scheme.isClopen_component hd
    (irreducibleComponent_mem_irreducibleComponents x.val.support)
  let V : X.X.Opens := ⟨irreducibleComponent x.val.support, hi.isOpen⟩
  let Y := X.openSub V
  let j : Y ⟶ X := X.openImm V
  have : IsOpenImmersion j.hom := inferInstanceAs (IsOpenImmersion V.ι)
  have : IsClosedImmersion j.hom :=
    IsClosedImmersion.of_isPreimmersion V.ι (by rw [V.range_ι]; exact hi.isClosed)
  have : IsQuasiProjective Y.π := by
    have : IsQuasiProjective V.ι := .of_isImmersion _
    exact inferInstanceAs (IsQuasiProjective (V.ι ≫ X.π))
  have : IrreducibleSpace Y.X := isIrreducible_iff_irreducibleSpace.mp
    (isIrreducible_irreducibleComponent (x := x.val.support))
  have hnY (y : Y.X) : IsDomain (Y.X.Os y) ∧ IsIntegrallyClosed (Y.X.Os y) := by
    obtain ⟨hdom, hic⟩ := hn (j.hom y)
    let e : X.X.Os (j.hom y) ≃+* Y.X.Os y :=
      RingEquiv.ofBijective (j.hom.mapOs y) (ConcreteCategory.bijective_of_isIso (j.hom.stalkMap y))
    have h : IsDomain (Y.X.Os y) := e.symm.injective.isDomain _
    exact ⟨h, IsIntegrallyClosed.of_equiv e⟩
  have emb : IsOpenEmbedding (j.pt : Y.ratPt → X.ratPt) := j.isOpenEmbedding_pt _
  have cl : IsClosedEmbedding (j.pt : Y.ratPt → X.ratPt) := j.isClosedEmbedding_pt _
  have hmem : x ∈ Set.range j.pt := by
    rw [j.ratPt_mem_range]
    change x.val.support ∈ Set.range V.ι
    rw [V.range_ι]
    exact mem_irreducibleComponent
  have sub : U ⊆ Set.range j.pt := hc.isPreconnected.subset_isClopen
    ⟨cl.isClosed_range, emb.isOpen_range⟩ ⟨x, hx, hmem⟩
  have lift : ∃ a : Y.ratPt, j.pt a = x := hmem
  let a : Y.ratPt := Classical.choose lift
  have ha : j.pt a = x := Classical.choose_spec lift
  have haU : j.pt a ∈ U := by rw [ha]; exact hx
  have hea : f =ᶠ[𝓝 (j.pt a)] g := by rw [ha]; exact he
  have eq : Set.EqOn (f ∘ j.pt) (g ∘ j.pt) (j.pt ⁻¹' U) :=
    ret_normal_maps Y hnY hz (ho.preimage emb.continuous)
      (hc.preimage_of_isOpenMap emb.injective emb.isOpenMap sub)
      (fun y h => (hf _ h).comp (j.regAt_pt y)) (fun y h => (hg _ h).comp (j.regAt_pt y))
      (x := a) haU (hea.comp_tendsto emb.continuous.continuousAt)
  intro z h
  obtain ⟨y, rfl⟩ := sub h
  exact eq (show y ∈ j.pt ⁻¹' U from h)

#print axioms ret_normal_maps_general

variable (X : SchFT ℂ) [IsQuasiProjective X.π]
    (hn : ∀ x : X.X, IsDomain (X.X.Os x) ∧ IsIntegrallyClosed (X.X.Os x))
    {D : Type*} [TopologicalSpace D] [Plots D] [T2Space D] (hz : LocallyHolSeparated D)
    {U : Set X.ratPt} (ho : IsOpen U) (hc : IsConnected U)

include hn hz ho hc

theorem ret_open_maps_general {f g : U → D} (hf : ∀ y, HolAt f y) (hg : ∀ y, HolAt g y)
    (V : Set U) (hv : IsOpen V) (hne : V.Nonempty) (he : Set.EqOn f g V) : f = g := by
  obtain ⟨x, hx⟩ := hne
  let F (p : U → D) := Function.extend Subtype.val p (fun _ : X.ratPt => p x)
  have e (p : U → D) (y : U) : F p y.val = p y :=
    Subtype.val_injective.extend_apply p _ y
  have H (p : U → D) (hp : ∀ y, HolAt p y) (y : X.ratPt) (hy : y ∈ U) : HolAt (F p) y := by
    apply (regAt_restrict (x := (⟨y, hy⟩ : U)) (f := F p) (ho.mem_nhds hy)).mp
    rw [show U.domRestrict (F p) = p from funext (e p)]
    exact hp _
  have eq : F f =ᶠ[𝓝 x.val] F g := by
    filter_upwards [(ho.isOpenMap_subtype_val V hv).eventually_mem
      (show x.val ∈ Subtype.val '' V from ⟨x, hx, rfl⟩)] with y hy
    obtain ⟨z, hz', rfl⟩ := hy
    exact (e f z).trans ((he hz').trans (e g z).symm)
  have h := ret_normal_maps_general X hn hz ho hc (H f hf) (H g hg) x.property eq
  exact funext fun y => (e f y).symm.trans ((h y.property).trans (e g y))

variable {G : Type*} [Group G] [MulAction G D]
    (hs : ∀ (g : G) (z : D), HolAt (fun d : D => g • d) z)
include hs

theorem ret_chart_continuation_general {f : U → D} (hf : ∀ y, HolAt f y) :
    chartContinuation G f := by
  intro g V hv hne he
  have h : (fun y => g • f y) = f :=
    ret_open_maps_general X hn hz ho hc (f := fun y => g • f y)
      (fun y => (hs g (f y)).comp (hf y)) hf V hv hne (fun y hy => he y hy)
  exact congrFun h

theorem ret_period_extend_general {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [Plots A] [Plots B] {f : A → D} {t : B → D} {p : U → A} {q : U → B}
    (hf : ∀ y, HolAt f y) (ht : ∀ y, HolAt t y)
    (hp : ∀ y, HolAt p y) (hq : ∀ y, HolAt q y) :
    ∀ (g : G) (V : Set U), IsOpen V → V.Nonempty →
      Set.EqOn (fun y => g • f (p y)) (t ∘ q) V →
      (fun y => g • f (p y)) = t ∘ q := by
  intro g
  exact ret_open_maps_general X hn hz ho hc (f := fun y => g • f (p y)) (g := t ∘ q)
    (fun y => (hs g _).comp ((hf _).comp (hp y))) (fun y => (ht _).comp (hq y))

#print axioms ret_chart_continuation_general
#print axioms ret_period_extend_general
end Positive
