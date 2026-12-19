import DimMinor
import VolumeRelations

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

noncomputable def minorList (d r : ℕ) (ps : List Poly) : List Poly :=
  (relationRows ps r).flatMap (fun gs => (literalTuples d r).map (minorCode gs))

theorem minorList_spec (d r : ℕ) (ps : List Poly) (p : Poly) :
    p ∈ minorList d r ps ↔ ∃ g : Fin r → Poly, (∀ j, g j ∈ ps) ∧
      ∃ a : Fin r → Fin d, p = minorCode (List.ofFn g) (List.ofFn fun j => (a j).val) := by
  obtain ⟨blocks, he, hb⟩ := relationRows_spec ps r
  rw [minorList, he, List.mem_flatMap]
  constructor
  · rintro ⟨gs, hgs, hp⟩
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hgs
    obtain ⟨cols, hc, h⟩ := List.mem_map.mp hp
    obtain ⟨a, rfl⟩ := (literalTuples_mem d r cols).mp hc
    exact ⟨g, (hb g).mp hg, a, h.symm⟩
  · rintro ⟨g, hg, a, rfl⟩
    refine ⟨List.ofFn g, List.mem_map.mpr ⟨g, (hb g).mpr hg, rfl⟩, ?_⟩
    exact List.mem_map.mpr ⟨_, (literalTuples_mem d r _).mpr ⟨a, rfl⟩, rfl⟩

#print axioms minorList_spec

end Q478.External
