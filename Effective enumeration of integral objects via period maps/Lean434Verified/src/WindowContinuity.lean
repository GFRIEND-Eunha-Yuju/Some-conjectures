import PathStabilizer

/-!
# Continuity of a comparison on a window

Over the common domain of two local inverse branches, transport along a
path stays on those branches. On a locally path-connected window this
identifies a transport-compatible fibre map locally with a continuous map.
-/

noncomputable section
open Set Topology
namespace Positive.PathGeneration.Window

variable {X R U V E Y : Type} [TopologicalSpace X] [TopologicalSpace U]
    [TopologicalSpace V] [TopologicalSpace E] [TopologicalSpace Y]
    {s t : R → X} {f : E → X} {g : Y → V}

/-- On a single chart the inverse branch gives the unique lift. -/
private theorem monodromy_in_chart (hf : IsCoveringMap f)
    (e : OpenPartialHomeomorph E X) (he : f = ⇑e) {x y : X} (γ : Path x y)
    (hγ : ∀ i, γ i ∈ e.target) (a : f ⁻¹' {x}) (ha : a.val ∈ e.source) :
    (hf.monodromy (.mk γ) a).val = e.symm y := by
  let δ : C(unitInterval, E) := ⟨e.symm ∘ γ,
    e.continuousOn_symm.comp_continuous γ.continuous hγ⟩
  have hδ : δ = hf.liftPath γ.toContinuousMap a.val (γ.source.trans a.property.symm) := by
    apply (hf.eq_liftPath_iff' _).mpr
    refine ⟨funext fun i => (congrFun he _).trans (e.right_inv (hγ i)), ?_⟩
    exact (congrArg e.symm ((γ.source.trans a.property.symm).trans (congrFun he _))).trans
      (e.left_inv ha)
  change hf.liftPath γ.toContinuousMap a.val _ 1 = _
  rw [← hδ]
  exact congrArg e.symm γ.target

/-- The `cont` field of `Window.Comparison` follows from compatibility
with transport along paths in the window. -/
theorem comparison_continuous [LocallyPathConnectedSpace U] (W : Window s t U V)
    (hf : IsCoveringMap f) (hg : IsCoveringMap g)
    (F : ∀ u, (g ⁻¹' {W.base u}) ≃ (f ⁻¹' {W.obj u}))
    (hF : ∀ u v (γ : Path u v) z,
      hf.monodromy (.mk (γ.map W.cont)) (F u z) =
        F v (hg.monodromy (.mk (γ.map W.etale.continuous)) z)) :
    Continuous (fun z : {z : U × Y // g z.2 = W.base z.1} =>
      (F z.val.1 ⟨z.val.2,z.property⟩).val) := by
  let Z := {z : U × Y // g z.2 = W.base z.1}
  have c₁ : Continuous (fun z : Z => z.val.1) := continuous_subtype_val.fst
  have c₂ : Continuous (fun z : Z => z.val.2) := continuous_subtype_val.snd
  apply continuous_iff_continuousAt.mpr
  intro z
  let y : g ⁻¹' {W.base z.val.1} := ⟨z.val.2,z.property⟩
  let x := F z.val.1 y
  obtain ⟨b,hy,hb⟩ := hg.isLocalHomeomorph y.val
  obtain ⟨a,hx,ha⟩ := hf.isLocalHomeomorph x.val
  have h₁ : W.base z.val.1 ∈ b.target := by
    rw [← show b y.val = W.base z.val.1 from (congrFun hb _).symm.trans y.property]
    exact b.map_source hy
  have h₂ : W.obj z.val.1 ∈ a.target := by
    rw [← show a x.val = W.obj z.val.1 from (congrFun ha _).symm.trans x.property]
    exact a.map_source hx
  have hD := pathComponentIn_mem_nhds (Filter.inter_mem
    ((b.open_target.preimage W.etale.continuous).mem_nhds h₁)
    ((a.open_target.preimage W.cont).mem_nhds h₂))
  apply ContinuousAt.congr_of_eventuallyEq
    ((a.continuousAt_symm h₂).comp_of_eq (x := z) (W.cont.comp c₁).continuousAt rfl)
  filter_upwards [c₁.continuousAt hD, c₂.continuousAt (b.open_source.mem_nhds hy)] with w hw hw'
  obtain ⟨γ,hγ⟩ := hw
  let y' : g ⁻¹' {W.base w.val.1} := ⟨w.val.2,w.property⟩
  have eq : hg.monodromy (.mk (γ.map W.etale.continuous)) y = y' := by
    apply Subtype.ext
    refine (monodromy_in_chart hg b hb (γ.map W.etale.continuous)
      (fun i => (hγ i).1) y hy).trans ?_
    exact (congrArg b.symm (y'.property.symm.trans (congrFun hb _))).trans (b.left_inv hw')
  have he := hF _ _ γ y
  rw [eq] at he
  exact (congrArg Subtype.val he.symm).trans
    (monodromy_in_chart hf a ha (γ.map W.cont) (fun i => (hγ i).2) x hx)

/-- The coarse space can supply the local path connectivity needed above. -/
theorem locallyPathConnectedSpace [LocallyPathConnectedSpace V] (W : Window s t U V) :
    LocallyPathConnectedSpace U := by
  refine ⟨fun u => ?_⟩
  obtain ⟨e,hu,_⟩ := W.etale u
  have h := (pathConnected_subset_basis e.open_target (e.map_source hu)).map e.symm
  rw [e.symm_map_nhds_eq hu] at h
  rw [Filter.hasBasis_self]
  intro B hB
  obtain ⟨S,hS,hSB⟩ := h.mem_iff.mp hB
  exact ⟨e.symm '' S, h.mem_of_mem hS, hS.2.1.image' (e.continuousOn_symm.mono hS.2.2), hSB⟩

#print axioms comparison_continuous
#print axioms locallyPathConnectedSpace

end Positive.PathGeneration.Window
end
