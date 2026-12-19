import TestSplit52Basis
import TestNormal52ReturnCompare

/-! # Descending the connected-intersection property through a proper resolution
The two maps in this criterion need not be coverings.  The dense locus can be
strictly smaller than the smooth locus. -/
noncomputable section
open Set Topology TopologicalSpace
namespace Positive.Whole.Component52
set_option autoImplicit false
section Topological
variable {Y X T : Type} [TopologicalSpace Y] [TopologicalSpace X] [TopologicalSpace T]

/-- Closedness only on the source suffices, even for an open target set. -/
theorem connected_preimage {f : Y → X} (hf : IsClosedMap f)
    (hc : ∀ x, IsConnected (f ⁻¹' {x})) {U : Set X} (hU : IsConnected U) :
    IsConnected (f ⁻¹' U) := by
  obtain ⟨x,hx⟩ := hU.1
  obtain ⟨y,(hy : f y = x)⟩ := (hc x).1
  refine ⟨⟨y,show f y ∈ U by rwa [hy]⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro A B hA hB cover ha hb
  have sub : U ⊆ f '' A ∪ f '' B := by
    intro t ht
    obtain ⟨z,(hz : f z = t)⟩ := (hc t).1
    exact (cover (show z ∈ f ⁻¹' U by rwa [mem_preimage,hz])).imp
      (fun h ↦ ⟨z,h,hz⟩) (fun h ↦ ⟨z,h,hz⟩)
  obtain ⟨a,hu,h⟩ := ha
  obtain ⟨b,hv,k⟩ := hb
  obtain ⟨t,ht,⟨c,hc',he⟩,d,hd,he'⟩ := isPreconnected_closed_iff.mp hU.2 _ _
    (hf A hA) (hf B hB) sub ⟨f a,hu,a,h,rfl⟩ ⟨f b,hv,b,k,rfl⟩
  have inc : f ⁻¹' {t} ⊆ f ⁻¹' U := preimage_mono (singleton_subset_iff.mpr ht)
  obtain ⟨z,hz,hm⟩ := isPreconnected_closed_iff.mp (hc t).2 A B hA hB (inc.trans cover)
    ⟨c,he,hc'⟩ ⟨d,he',hd⟩
  exact ⟨z,inc hz,hm⟩

/-- A disconnection on the puncture would extend to a separation of the whole
open, since the two relative closures cannot meet in any of the small charts. -/
theorem connected_on_dense {R : Set Y} (hd : Dense R)
    (small : ∀ y : Y, ∀ W ∈ 𝓝 y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ W ∧ IsConnected (V ∩ R))
    {U : Set Y} (ho : IsOpen U) (hu : IsConnected U) : IsConnected (U ∩ R) := by
  refine ⟨hd.inter_open_nonempty _ ho hu.1, ?_⟩
  intro A B hA hB cover ha hb
  have sub : U ⊆ closure ((U ∩ R) ∩ A) ∪ closure ((U ∩ R) ∩ B) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    intro y hy
    apply mem_closure_iff.mpr
    intro W hw hwy
    obtain ⟨z,⟨hz,hzu⟩,hr⟩ := hd.inter_open_nonempty _ (hw.inter ho) ⟨y,hwy,hy⟩
    exact ⟨z,hz,hzu,hr⟩
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨y,hy,hya,hyb⟩ := isPreconnected_closed_iff.mp hu.2 _ _ isClosed_closure
    isClosed_closure sub ⟨a,ha.1.1,subset_closure ha⟩ ⟨b,hb.1.1,subset_closure hb⟩
  obtain ⟨V,hV,hyV,le,con⟩ := small y U (ho.mem_nhds hy)
  obtain ⟨p,hp,⟨_,hpr⟩,hpa⟩ := mem_closure_iff.mp hya V hV hyV
  obtain ⟨q,hq,⟨_,hqr⟩,hqb⟩ := mem_closure_iff.mp hyb V hV hyV
  obtain ⟨z,⟨hz,hzr⟩,hzab⟩ := con.2 A B hA hB (fun _ h ↦ cover ⟨le h.1,h.2⟩)
    ⟨p,⟨hp,hpr⟩,hpa⟩ ⟨q,⟨hq,hqr⟩,hqb⟩
  exact ⟨z,⟨le hz,hzr⟩,hzab⟩
end Topological
#print axioms connected_preimage
#print axioms connected_on_dense
end Positive.Whole.Component52
end
