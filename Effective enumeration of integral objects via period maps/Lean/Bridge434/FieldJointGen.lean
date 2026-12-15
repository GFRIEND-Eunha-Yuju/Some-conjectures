import HermiteCommon

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1500

theorem joint_gen (K : IntermediateField ℚ ℂ) [NumberField K] {ι : Type} [Fintype ι]
    (x : ι → qbar) :
    ∃ (E : IntermediateField ℚ ℂ) (_ : NumberField E), K ≤ E ∧ ∀ j, (x j : ℂ) ∈ E := by
  classical
  let b := Module.finBasis ℚ K
  let l := (Finset.univ.toList.map (fun i => inclQbar K (b i))) ++ Finset.univ.toList.map x
  refine ⟨genField l, numberField_genField l, ?_, ?_⟩
  · intro z hz
    have hb (i) : K.val (b i) ∈ genField l := by
      have hi : inclQbar K (b i) ∈ l :=
        List.mem_append_left _ (List.mem_map.mpr ⟨i, by simp, rfl⟩)
      exact mem_genField l hi
    change K.val.toLinearMap (⟨z, hz⟩ : K) ∈ genField l
    rw [← b.sum_repr (⟨z, hz⟩ : K), map_sum]
    apply (genField l).toSubalgebra.toSubmodule.sum_mem
    intro i _
    rw [map_smul]
    exact (genField l).toSubalgebra.toSubmodule.smul_mem _ (hb i)
  · intro j
    apply mem_genField l
    exact List.mem_append_right _ (List.mem_map.mpr ⟨j, by simp, rfl⟩)

#print axioms joint_gen
end Q478.External
