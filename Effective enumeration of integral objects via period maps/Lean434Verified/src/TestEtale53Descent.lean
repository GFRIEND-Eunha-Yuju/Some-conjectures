import TestEtale53Orbit

/-! # Descending an endpoint lift through a branched open map

The chosen inverse to the modification need not be continuous at exceptional
points. We prove continuity exactly where it is forced, descend there, then
use punctured charts upstairs to move arbitrary loops into this locus.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 7800
set_option synthInstance.maxHeartbeats 650000
namespace Positive.TheoremSix.Etale53
open Comparison50 Comparison51
local notation "s₀" => Sp.pt (RingHom.id ℂ)
open private kill_dense from TestKlt51
variable {X A Y Z E : Type} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace E]

private theorem descend (f : C(Y,X)) (a : C(A,X)) (e : C(Z,Y)) (g : C(Z,A))
    (fac : ∀ z, f (e z) = a (g z)) (op : IsOpenMap a) (cl : IsClosedMap g)
    {R : Set X} (fi : InjOn f (f ⁻¹' R)) (gi : InjOn g (g ⁻¹' (a ⁻¹' R)))
    (u : A → Z) (gu : ∀ v, g (u v) = v) {q : E → Y} (s : Z → E)
    {V : Set A} (ov : IsOpen V) (cs : ContinuousOn s (g ⁻¹' V))
    (es : ∀ z, g z ∈ V → q (s z) = e z)
    (inv : ∀ v ∈ V, ∀ w ∈ V, a v ∈ R → a v = a w → s (u v) = s (u w)) :
    ∃ L : ↥(f ⁻¹' (a '' V) ∩ f ⁻¹' R) → E, Continuous L ∧ ∀ y, q (L y) = y.val := by
  let D := f ⁻¹' (a '' V) ∩ f ⁻¹' R
  have ex (y : D) : ∃ v ∈ V, a v = f y.val := y.property.1
  choose v hv eq using ex
  have good (y : D) : a (v y) ∈ R := by rw [eq]; exact y.property.2
  have cu (y : D) : ContinuousAt u (v y) := by
    intro N hN
    obtain ⟨T,hT,ot,ut⟩ := mem_nhds_iff.mp hN
    have sub : g ⁻¹' {v y} ⊆ T := by
      intro z hz
      have gz : g z = v y := hz
      have h (w) (hw : g w = v y) : w ∈ g ⁻¹' (a ⁻¹' R) := by
        change a (g w) ∈ R; rw [hw]; exact good y
      rwa [gi (h z gz) (h _ (gu _)) (gz.trans (gu _).symm)]
    obtain ⟨B,ob,hb,sub'⟩ := shrink_under_closed_map cl ot sub
    apply mem_of_superset (ob.mem_nhds hb)
    intro w hw
    exact hT (sub' (show g (u w) ∈ B by rw [gu]; exact hw))
  refine ⟨fun y ↦ s (u (v y)),continuous_iff_continuousAt.mpr ?_,?_⟩
  · intro y N hn
    have cv := cs.continuousAt ((ov.preimage g.continuous).mem_nhds
      (show g (u (v y)) ∈ V by rw [gu]; exact hv y))
    have h : (s ∘ u) ⁻¹' N ∈ 𝓝 (v y) := (cv.comp (cu y)) hn
    obtain ⟨B,sub,ob,hb⟩ := mem_nhds_iff.mp (inter_mem (ov.mem_nhds (hv y)) h)
    have cf : Continuous (fun z : D ↦ f z.val) := f.continuous.comp continuous_subtype_val
    apply mem_of_superset (((op B ob).preimage cf).mem_nhds
      (show f y.val ∈ a '' B from ⟨v y,hb,eq y⟩))
    rintro z ⟨w,hw,ew⟩
    change s (u (v z)) ∈ N
    rw [inv _ (hv z) w (sub hw).1 (good z) ((eq z).trans ew.symm)]
    exact (sub hw).2
  · intro y
    have h : f (e (u (v y))) = f y.val := by rw [fac,gu,eq]
    rw [es _ (by rw [gu]; exact hv y)]
    exact fi (show f (e (u (v y))) ∈ R by rw [h]; exact y.property.2) y.property.2 h

/-- Kill every loop on the original fibre; no lifting of paths through the
branch locus, and no section on that fibre, are required. -/
theorem kill_window [LocallyPathConnectedSpace Y]
    (sc : ∀ y : Y, ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ SimplyConnectedSpace V)
    (f : C(Y,X)) (a : C(A,X)) (e : C(Z,Y)) (g : C(Z,A))
    (fac : ∀ z, f (e z) = a (g z)) (op : IsOpenMap a) (cl : IsClosedMap g)
    {R : Set X} (oR : IsOpen R) (den : Dense (f ⁻¹' R))
    (fi : InjOn f (f ⁻¹' R)) (gi : InjOn g (g ⁻¹' (a ⁻¹' R)))
    (chart : ∀ y {N : Set Y}, N ∈ 𝓝 y → ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ V ⊆ N ∧
      IsSimplyConnected V ∧ IsConnected (V ∩ f ⁻¹' R))
    (t : A) (u : A → Z) (gu : ∀ v, g (u v) = v) {y₀ : Y} (s : Z → Endpoint.Class y₀)
    {V : Set A} (ov : IsOpen V) (tv : t ∈ V) (cs : ContinuousOn s (g ⁻¹' V))
    (es : ∀ z, g z ∈ V → (s z).dest = e z)
    (inv : ∀ v ∈ V, ∀ w ∈ V, a v ∈ R → a v = a w → s (u v) = s (u w)) :
    VanishingLoops (f ⁻¹' {a t}) := by
  let N := f ⁻¹' (a '' V)
  let D := N ∩ f ⁻¹' R
  have onb : IsOpen N := (op V ov).preimage f.continuous
  have od : IsOpen D := onb.inter (oR.preimage f.continuous)
  have := od.locallyPathConnectedSpace
  have := onb.locallyPathConnectedSpace
  let j : C(N,Y) := ⟨Subtype.val,continuous_subtype_val⟩
  let k : C(D,N) := ⟨inclusion inter_subset_left,continuous_inclusion _⟩
  obtain ⟨L,cL,eL⟩ := descend f a e g fac op cl fi gi u gu (q := Endpoint.Class.dest) s ov cs es inv
  have van (z : D) (γ : FundamentalGroup D z) : FundamentalGroup.map (j.comp k) z γ = 1 :=
    Endpoint.map_eq_one sc (j.comp k) L cL eL z γ
  have dk : DenseRange k := by
    apply (den.preimage onb.isOpenMap_subtype_val).mono
    exact fun z hz ↦ ⟨⟨z.val,z.property,hz⟩,rfl⟩
  have small (y : N) : ∃ V ∈ 𝓝 y, IsSimplyConnected V ∧ IsPathConnected (k ⁻¹' V) := by
    obtain ⟨B,ob,hb,sub,sim,con⟩ := chart y (onb.mem_nhds y.property)
    have opb := ob.preimage j.continuous
    refine ⟨j ⁻¹' B,opb.mem_nhds hb,onb.isOpenEmbedding_subtypeVal.isEmbedding.isSimplyConnected_image.mp ?_,
      (opb.preimage k.continuous).isConnected_iff_isPathConnected.mp ?_⟩
    · change IsSimplyConnected (j '' (j ⁻¹' B))
      rw [image_preimage_eq_inter_range,show range j = N from Subtype.range_coe,inter_eq_self_of_subset_left sub]
      exact sim
    have he : (Subtype.val : D → Y) '' (k ⁻¹' (j ⁻¹' B)) = B ∩ f ⁻¹' R := by
      ext z
      exact ⟨by rintro ⟨w,hw,rfl⟩; exact ⟨hw,w.property.2⟩,fun h ↦ ⟨⟨z,sub h.1,h.2⟩,h.1,rfl⟩⟩
    rw [← he] at con
    exact ⟨con.1.of_image,od.isOpenEmbedding_subtypeVal.isInducing.isPreconnected_image.mp con.2⟩
  let K := f ⁻¹' {a t}
  have sub : K ⊆ N := fun y hy ↦ ⟨t,tv,(show f y = a t from hy).symm⟩
  let l : C(K,N) := ⟨inclusion sub,continuous_inclusion sub⟩
  let b : K := ⟨e (u t),show f (e (u t)) = a t by rw [fac,gu]⟩
  refine ⟨b,fun γ ↦ ?_⟩
  change γ.toPath.map (j.comp l) = .refl (j (l b))
  rw [Path.Homotopic.Quotient.map_comp]
  exact kill_dense j k dk small van (l b) (FundamentalGroup.map l b γ)

#print axioms kill_window
end Positive.TheoremSix.Etale53
