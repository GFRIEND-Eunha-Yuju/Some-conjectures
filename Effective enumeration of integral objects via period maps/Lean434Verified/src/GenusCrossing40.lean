import GenusBoundaryModels40

/-! # Mixed boundary: a common exceptional set for all the filtered pieces

Use the closure of the omitted part, not a pointwise disjointness assumption.
This construction also works when the two sorts of components meet. -/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open scoped ENat
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxSize 8500
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng

/-- The locus where a germ of the smaller closed set can differ from the
larger one *on* the smaller set. -/
def mixedEdge {X : Scheme.{0}} (D E : Set X) : Set X := D ∩ closure (E \ D)

variable {X : Scheme.{0}} {D E : Set X}

theorem mixedEdge_closed (h : IsClosed D) (E : Set X) : IsClosed (mixedEdge D E) :=
  h.inter isClosed_closure

theorem mixedEdge_germ (i : D ⊆ E) {x : X} (hd : x ∈ D) (hx : x ∉ mixedEdge D E) :
    D =ᶠ[𝓝 x] E := by
  have hn : x ∈ (closure (E \ D))ᶜ := fun h ↦ hx ⟨hd,h⟩
  apply eventuallyEqSet_iff.mpr
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hn] with z hz
  exact ⟨@i z,fun he ↦ Classical.byContradiction fun ha ↦ hz (subset_closure ⟨he,ha⟩)⟩

/-- The two strict specializations are generic → omitted → active. In
particular we need neither transversality of the components nor purity. -/
theorem mixedEdge_codim [NoetherianSpace X] [IrreducibleSpace X]
    (hd : IsClosed D) (he : IsClosed E) (hp : Eᶜ.Nonempty) :
    ∀ x ∈ mixedEdge D E, 1 < Order.coheight x := by
  obtain ⟨p,pm⟩ := hp
  have hg : genericPoint X ∉ E := (genericPoint_specializes p).mem_open he.isOpen_compl pm
  obtain ⟨C,hf,hc,hi,eq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible he
  let A := {T ∈ C | ¬ T ⊆ D}
  have ha : A.Finite := hf.subset fun _ h ↦ h.1
  have hcl : IsClosed (⋃ T ∈ A, T) := ha.isClosed_biUnion fun T h ↦ hc T h.1
  have hsub : E \ D ⊆ ⋃ T ∈ A, T := by
    rintro z ⟨hz,hn⟩
    rw [eq] at hz
    obtain ⟨T,ht,hz⟩ := Set.mem_sUnion.mp hz
    exact Set.mem_biUnion ⟨ht,fun h ↦ hn (h hz)⟩ hz
  rintro x ⟨hx,hx'⟩
  obtain ⟨T,ht,hm⟩ := Set.mem_iUnion₂.mp (closure_minimal hsub hcl hx')
  obtain ⟨y,hy⟩ := QuasiSober.sober (hi T ht.1) (hc T ht.1)
  have hye : y ∈ E := by rw [eq]; exact Set.mem_sUnion_of_mem hy.mem ht.1
  have hyd : y ∉ D := fun h ↦ ht.2 fun _ hz ↦ (hy.specializes hz).mem_closed hd h
  have hxy : x < y := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (hy.specializes hm))
    (fun le ↦ hyd ((Scheme.le_iff_specializes.mp le).mem_closed hd hx))
  have hyg : y < genericPoint X := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr
    (genericPoint_specializes y)) (fun le ↦ hg ((Scheme.le_iff_specializes.mp le).mem_closed he hye))
  have h1 : 1 ≤ Order.coheight y := (le_add_self.trans (Order.coheight_add_one_le hyg))
  exact lt_of_lt_of_le (by norm_num :
    (1 : ℕ∞) < 1 + 1) ((add_le_add h1 le_rfl).trans (Order.coheight_add_one_le hxy))

/-- A dimension-two exceptional set is finite, not just a proper subset. -/
theorem finite_surface_codim [NoetherianSpace X] {S : Set X}
    (hd : topologicalKrullDim X ≤ 2) (hs : IsClosed S) (hc : ∀ x ∈ S, 1 < Order.coheight x) :
    S.Finite := by
  obtain ⟨C,hf,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  rw [he]
  apply hf.sUnion
  intro T hT
  obtain ⟨x,hx⟩ := QuasiSober.sober (hir T hT) (hcl T hT)
  have hxS : x ∈ S := by rw [he]; exact Set.mem_sUnion_of_mem hx.mem hT
  apply (Set.finite_singleton x).subset
  intro y hy
  by_contra hne
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr (hx.specializes hy))
    (fun le ↦ hne ((Scheme.le_iff_specializes.mp le).antisymm (hx.specializes hy)).eq)
  have hy' : Order.coheight y ≤ 2 := WithBot.coe_le_coe.mp
    ((Scheme.coheight_le_dim y).trans (by simpa using hd))
  exact (hc x hxS).not_ge ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((Order.coheight_add_one_le hlt).trans hy'))
end Positive.Active.Deng
end
