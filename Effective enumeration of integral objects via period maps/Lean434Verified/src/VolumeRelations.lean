import LiteralTuples
import VolumeRows

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

def relationRows (ps : List Poly) (r : ℕ) : List (List Poly) :=
  (literalTuples ps.length r).map (fun l => l.map (fun j => ps[j]?.getD []))

theorem relationRows_computable : Computable₂ relationRows := by
  let tuples : ℕ × ℕ → List (List ℕ) := fun t => literalTuples t.1 t.2
  have hc : Computable tuples := literalTuples_computable
  have ht := eff_iff_computable.mpr hc
  change Computable (fun t : List Poly × ℕ =>
    (tuples (t.1.length, t.2)).map (fun l => l.map (fun j => t.1[j]?.getD [])))
  apply eff_iff_computable.mp
  eff

theorem relationRows_spec (ps : List Poly) (r : ℕ) :
    ∃ blocks : List (Fin r → Poly), relationRows ps r = blocks.map List.ofFn ∧
      ∀ b : Fin r → Poly, b ∈ blocks ↔ ∀ i, b i ∈ ps := by
  obtain ⟨m, e, he⟩ := literalTuples_spec ps.length r
  refine ⟨List.ofFn (fun j : Fin m => fun i => ps.get (e j i)), ?_, ?_⟩
  · rw [relationRows, he, List.map_ofFn, List.map_ofFn]
    apply congrArg List.ofFn
    funext j
    simp only [Function.comp_apply, List.map_ofFn]
    apply congrArg List.ofFn
    funext i
    simp [List.getElem?_eq_getElem, List.get_eq_getElem]
  · intro b
    rw [List.mem_ofFn]
    constructor
    · rintro ⟨j, rfl⟩ i
      exact List.get_mem ps (e j i)
    · intro hb
      choose f hf using fun i => List.mem_iff_get.mp (hb i)
      refine ⟨e.symm f, ?_⟩
      funext i
      simp only [Equiv.apply_symm_apply, hf]

#print axioms relationRows_computable
#print axioms relationRows_spec

end Q478.External
