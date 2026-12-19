import TestKlt50Paths

/-! # Local descent along a dominating modification

The small comparison is proved over the window, but loops are killed in the
original resolution. Neither a global section nor a proper retraction of the
window is required. -/
noncomputable section
open Set Topology Filter Q478.Res Q478.Res.Glue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
namespace Positive.TheoremSix.Comparison50
variable {X Y U V Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace Z]

private theorem factor_through (a : C(U,X)) (ha : IsEmbedding a) (h : C(Y,X))
    (sub : ∀ y, h y ∈ range a) : ∃ p : C(Y,U), ∀ y, a (p y) = h y := by
  choose p hp using sub
  have eq : a ∘ p = h := funext hp
  exact ⟨⟨p,ha.isInducing.continuous_iff.mpr (eq.symm ▸ h.continuous)⟩,hp⟩

/-- The inclusion of the large fibre factors continuously through the
small source. Its composite to the small base is constant. -/
private theorem contract_in_window (f : C(Y,X)) (a : C(U,X)) (b : C(V,Y))
    (ha : IsEmbedding a) (hb : IsEmbedding b) (ran : range b = f ⁻¹' range a)
    (p : C(V,U)) (sq : ∀ v, a (p v) = f (b v))
    (hi : ∀ v, Function.Injective (FundamentalGroup.map p v)) (u : U)
    (hn : (f ⁻¹' {a u}).Nonempty) : VanishingLoops (f ⁻¹' {a u}) := by
  let S := f ⁻¹' {a u}
  let j : C(S,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  have hj (y : S) : j y ∈ range b := ran.symm ▸ (show f y.val ∈ range a from
    ⟨u,(show f y.val = a u from y.property).symm⟩)
  obtain ⟨k,hk⟩ := factor_through b hb j hj
  have hu (y : S) : p (k y) = u := ha.injective (by rw [sq,hk]; exact y.property)
  let r : C(S,↥({u} : Set U)) := ⟨fun y ↦ ⟨p (k y),hu y⟩,
    (p.continuous.comp k.continuous).subtype_mk _⟩
  let i : C(↥({u} : Set U),U) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨y,hy⟩ := hn
  let s : S := ⟨y,hy⟩
  refine ⟨s,fun γ ↦ ?_⟩
  have he : γ.toPath.map r = .refl (r s) := Subsingleton.elim (FundamentalGroup.map r s γ) 1
  have h : γ.toPath.map k = .refl (k s) := by
    change FundamentalGroup.map k s γ = 1
    apply hi (k s)
    rw [map_one]
    change (γ.toPath.map k).map p = .refl (p (k s))
    rw [← Path.Homotopic.Quotient.map_comp]
    change γ.toPath.map (i.comp r) = .refl (p (k s))
    rw [Path.Homotopic.Quotient.map_comp,he]
    rfl
  have eq : j = b.comp k := ContinuousMap.ext fun w ↦ (hk w).symm
  change γ.toPath.map j = .refl (j s)
  rw [eq,Path.Homotopic.Quotient.map_comp,h]
  rfl

/-- A dominating proper comparison over an open window gives both fibre
conditions for the original map over every point of the window. -/
theorem window [LocallyPathConnectedSpace V] [T2Space V] [LocallyPathConnectedSpace Z]
    (f : C(Y,X)) (a : C(U,X)) (b : C(V,Y)) (ha : IsEmbedding a) (hb : IsOpenEmbedding b)
    (ran : range b = f ⁻¹' range a) (R : Set X) (op : IsOpen R) (den : Dense (f ⁻¹' R))
    (inj : InjOn f (f ⁻¹' R)) (loc : ∀ y, ∃ W : Set V, IsOpen W ∧ y ∈ W ∧
      IsSimplyConnected W ∧ IsConnected (W ∩ (f.comp b) ⁻¹' R))
    (e : C(Z,Y)) (g : C(Z,U)) (fac : ∀ z, f (e z) = a (g z))
    (pr : IsProperMap g) (conn : ∀ u, IsConnected (g ⁻¹' {u}))
    (hi : ∀ z, Function.Injective (FundamentalGroup.map g z))
    {x : X} (hx : x ∈ range a) : IsConnected (f ⁻¹' {x}) ∧ VanishingLoops (f ⁻¹' {x}) := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨p,hp⟩ := factor_through a ha (f.comp b) fun v ↦
    show b v ∈ f ⁻¹' range a from ran ▸ mem_range_self v
  obtain ⟨d,hd⟩ := factor_through b hb.isEmbedding e fun z ↦ by rw [ran]; exact ⟨g z,(fac z).symm⟩
  have sq (v) : a (p v) = f (b v) := hp v
  have hpd : p.comp d = g := ContinuousMap.ext fun z ↦ ha.injective (by
    change a (p (d z)) = a (g z)
    rw [sq,hd,fac])
  have hR : p ⁻¹' (a ⁻¹' R) = (f.comp b) ⁻¹' R := by
    ext v
    change a (p v) ∈ R ↔ f (b v) ∈ R
    rw [sq]
  have dense : Dense (p ⁻¹' (a ⁻¹' R)) := hR.symm ▸ den.preimage hb.isOpenMap
  have mono : InjOn p (p ⁻¹' (a ⁻¹' R)) := by
    rw [hR]
    intro v hv w hw eq
    exact hb.injective (inj hv hw (by rw [← sq,← sq,eq]))
  have hpi := transfer_injective p d g hpd (a ⁻¹' R) (op.preimage a.continuous)
    dense mono (by rw [hR]; exact loc) pr.isClosedMap conn hi
  have proper : IsProperMap d := isProperMap_of_comp_of_t2 d.continuous p.continuous
    (show IsProperMap (p.comp d) from hpd.symm ▸ pr)
  have sur (v : V) : v ∈ range d := by
    apply closure_minimal _ proper.isClosed_range (dense v)
    intro w hw
    obtain ⟨z,hz⟩ := (conn (p w)).nonempty
    have eq : p (d z) = p w := (DFunLike.congr_fun hpd z).trans hz
    exact ⟨z,mono (show p (d z) ∈ a ⁻¹' R from eq.symm ▸ (show p w ∈ a ⁻¹' R from hw)) hw eq⟩
  have image : e '' (g ⁻¹' {u}) = f ⁻¹' {a u} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact (fac z).trans (congrArg a (show g z = u from hz))
    intro hy
    have hr : y ∈ range b := by rw [ran]; exact ⟨u,(show f y = a u from hy).symm⟩
    obtain ⟨v,rfl⟩ := hr
    obtain ⟨z,rfl⟩ := sur v
    refine ⟨z,ha.injective ?_,(hd z).symm⟩
    rw [← fac,← hd]
    exact hy
  have hc : IsConnected (f ⁻¹' {a u}) := image ▸ (conn u).image e e.continuous.continuousOn
  exact ⟨hc,contract_in_window f a b ha hb.isEmbedding ran p sq hpi u hc.nonempty⟩

#print axioms window
end Positive.TheoremSix.Comparison50
