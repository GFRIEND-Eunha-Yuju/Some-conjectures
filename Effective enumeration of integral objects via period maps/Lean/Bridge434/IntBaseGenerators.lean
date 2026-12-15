import IntEnum

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open IntermediateField

namespace Q478.External

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 1500

theorem can_int_base_generators :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      FIND k : List K, IntermediateField.adjoin ℚ {x | x ∈ k} = ⊤) := by
  letI := enum_algebraic
  letI := orbit_algebraic
  eff_intro K _ hK
  eff_obtain l hl := hK
  eff_obtain k hk : FIND k : List K, k.map (inclQbar K) = l
  · eff_search
    · let f : {x // x ∈ l} → K := fun x => ⟨x.val, hl.symm ▸ mem_genField l x.property⟩
      refine ⟨l.attach.map f, ?_⟩
      rw [List.map_map]
      change l.attach.map (fun i => id i.val) = l
      rw [List.attach_map_val, List.map_id]
    · eff
    · eff
  eff_use k
  · eff
  have he : (IntermediateField.adjoin ℚ {x | x ∈ k}).map K.val = K := by
    rw [adjoin_map]
    calc
      _ = genField (k.map (inclQbar K)) := by
        unfold genField
        congr 1
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨inclQbar K y, List.mem_map_of_mem hy, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
          exact ⟨a, ha, rfl⟩
      _ = K := by rw [hk, ← hl]
  apply top_unique
  intro x _
  have hx : K.val x ∈ (IntermediateField.adjoin ℚ {x | x ∈ k}).map K.val := by
    rw [he]
    exact x.property
  obtain ⟨y, hy, heq⟩ := hx
  exact K.val.injective heq ▸ hy

#print axioms can_int_base_generators

end Q478.External

