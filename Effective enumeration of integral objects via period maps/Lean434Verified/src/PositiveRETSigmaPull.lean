import Mathlib

namespace Positive

theorem ret_sigma_pull {ι : Type} {A : ι → Type} [∀ i, TopologicalSpace (A i)]
    {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (d : (Σ i, A i) ≃ₜ X) (f : E → X) (hf : Continuous f) :
    ∃ e : (Σ i, {w : A i × E // d ⟨i,w.1⟩ = f w.2}) ≃ₜ E,
      ∀ z, e z = z.2.val.2 := by
  let P (i : ι) := {w : A i × E // d ⟨i,w.1⟩ = f w.2}
  let q : (Σ i, P i) → E := fun z => z.2.val.2
  have bij : Function.Bijective q := by
    constructor
    · rintro ⟨i, ⟨⟨a,x⟩,ha⟩⟩ ⟨j, ⟨⟨b,y⟩,hb⟩⟩ h
      change x = y at h
      subst y
      have e : (⟨i,a⟩ : Σ k, A k) = ⟨j,b⟩ := d.injective (ha.trans hb.symm)
      cases e
      rfl
    · intro y
      obtain ⟨⟨i,a⟩,ha⟩ := d.surjective (f y)
      exact ⟨⟨i, ⟨(a,y),ha⟩⟩,rfl⟩
  refine ⟨(Equiv.ofBijective q bij).toHomeomorphOfContinuousOpen ?_ ?_, fun _ => rfl⟩
  · exact continuous_sigma_iff.mpr fun i =>
      continuous_snd.comp (continuous_subtype_val (p := fun w : A i × E => d ⟨i,w.1⟩ = f w.2))
  · apply isOpenMap_sigma.mpr
    intro i U hU
    obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
    apply isOpen_iff_forall_mem_open.mpr
    rintro _ ⟨⟨⟨a,x⟩,ha⟩,hx,rfl⟩
    change (a,x) ∈ V at hx
    obtain ⟨u,v,hu,hv,au,xv,sub⟩ := isOpen_prod_iff.mp hV a x hx
    have ho : IsOpen ((Sigma.mk i : A i → Σ k, A k) '' u) := by
      apply isOpen_sigma_iff.mpr
      intro j
      by_cases h : i = j
      · subst j
        rw [Set.preimage_image_eq _ (sigma_mk_injective (β := A))]
        exact hu
      · have he : (Sigma.mk j : A j → Σ k, A k) ⁻¹' (Sigma.mk i '' u) = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro b ⟨c,_,hc⟩
          exact h (congrArg Sigma.fst hc)
        rw [he]
        exact isOpen_empty
    refine ⟨v ∩ f ⁻¹' (d '' (Sigma.mk i '' u)), ?_,
      hv.inter ((d.isOpenMap _ ho).preimage hf), xv, ⟨i,a⟩, ⟨a,au,rfl⟩, ha⟩
    rintro y ⟨yv,_,⟨b,bu,rfl⟩,hb⟩
    exact ⟨⟨(b,y),hb⟩,sub (show (b,y) ∈ u ×ˢ v from ⟨bu,yv⟩),rfl⟩

end Positive
