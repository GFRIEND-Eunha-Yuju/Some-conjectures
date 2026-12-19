import TestGrowth55Order

/-! A basis with distinct orders, without assuming a priori that
any particular valuation slice or flag semigroup is finitely generated. -/
noncomputable section
open Module Function
namespace Positive.Active.Deng.Growth55.FlagOrder
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K F G : Type} [Field K] [Field F] [Algebra K F]
  [AddCommGroup G] [LinearOrder G] (v : FlagOrder K F G)

/-- On a finite-dimensional subspace the number of different orders is
exactly its dimension. -/
theorem basis (U : Submodule K F) [Module.Finite K U] :
    ∃ x : Fin (finrank K U) → F, (∀ i, x i ∈ U ∧ x i ≠ 0) ∧ Injective (fun i ↦ v.ord (x i)) := by
  classical
  let I : Set G := {g | ∃ a ∈ U, a ≠ (0 : F) ∧ v.ord a = g}
  have chooseOne (i : I) : ∃ a ∈ U, a ≠ (0 : F) ∧ v.ord a = i.val := i.property
  choose y hy hn he using chooseOne
  have inj : Injective (fun i ↦ v.ord (y i)) := fun i j h ↦
    Subtype.ext ((he i).symm.trans (h.trans (he j)))
  have ind : LinearIndependent K (fun i ↦ (⟨y i,hy i⟩ : U)) :=
    LinearIndependent.of_comp U.subtype (v.independent hn inj)
  let := ind.finite
  let := Fintype.ofFinite I
  let W := Submodule.span K (Set.range y)
  have hu : U ≤ W := by
    by_contra h
    have xs : ∃ x ∈ U, x ∉ W := Set.not_subset.mp h
    let t := Finset.univ.filter (fun i : I ↦ ∃ x ∈ U, x ∉ W ∧ v.ord x = i.val)
    have ht (x : F) (hx : x ∈ U) (hw : x ∉ W) : ∃ i ∈ t, i.val = v.ord x := by
      have nz : x ≠ 0 := fun e ↦ hw (e.symm ▸ W.zero_mem)
      exact ⟨⟨_,x,hx,nz,rfl⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _, x,hx,hw,rfl⟩,rfl⟩
    obtain ⟨a,ha,hna⟩ := xs
    obtain ⟨i,hi,_⟩ := ht a ha hna
    obtain ⟨j,hj,hmax⟩ := t.exists_max_image (fun i ↦ i.val) ⟨i,hi⟩
    obtain ⟨x,hx,hw,ex⟩ := (Finset.mem_filter.mp hj).2
    have nz : x ≠ 0 := fun e ↦ hw (e.symm ▸ W.zero_mem)
    obtain ⟨c,hc⟩ := v.cancel nz (hn j) (ex.trans (he j).symm)
    have hsub : x - c • y j ∉ W := by
      intro hs
      have hcy := W.smul_mem c (Submodule.subset_span (Set.mem_range_self j) : y j ∈ W)
      exact hw (by simpa using W.add_mem hs hcy)
    obtain ⟨k,hk,ek⟩ := ht _ (U.sub_mem hx (U.smul_mem _ (hy j))) hsub
    exact (hc.resolve_left (fun e ↦ hsub (e.symm ▸ W.zero_mem))).not_ge
      (by rw [ex,← ek]; exact hmax k hk)
  have : Module.Finite K W := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range y))
  have le : finrank K U ≤ Fintype.card I :=
    (Submodule.finrank_mono hu).trans (finrank_range_le_card y)
  let e := (Fintype.equivFinOfCardEq (le.antisymm ind.fintype_card_le_finrank).symm).symm
  exact ⟨fun i ↦ y (e i),fun i ↦ ⟨hy _,hn _⟩,inj.comp e.injective⟩

#print axioms basis
end Positive.Active.Deng.Growth55.FlagOrder
