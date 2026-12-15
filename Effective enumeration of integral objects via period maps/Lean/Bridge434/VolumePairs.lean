import LiteralTuples

namespace Q478.External

set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 1000

def orderedPairs (d n : ℕ) : List (List (ℕ × ℕ)) :=
  (literalTuples (d * d) n).map fun l => l.map fun i => (i / d, i % d)

open Primrec in
theorem orderedPairs_computable : Computable₂ orderedPairs := by
  have hp : Primrec (fun z : ℕ × ℕ => (z.2 / z.1, z.2 % z.1)) :=
    (nat_div.comp snd fst).pair (nat_mod.comp snd fst)
  have hl : Primrec (fun z : ℕ × List ℕ => z.2.map fun i => (i / z.1, i % z.1)) :=
    snd.list_map (.mk (hp.comp ((fst.comp fst).pair snd)))
  have h : Primrec (fun z : ℕ × List (List ℕ) =>
      z.2.map fun l => l.map fun i => (i / z.1, i % z.1)) := by
    exact snd.list_map (.mk (hl.comp ((fst.comp fst).pair snd)))
  have ht : Computable (fun z : ℕ × ℕ => literalTuples (z.1 * z.1) z.2) :=
    literalTuples_computable.comp (nat_mul.comp fst fst).to_comp Computable.snd
  exact .mk (h.to_comp.comp (Computable.fst.pair ht))

theorem orderedPairs_spec (d n : ℕ) :
    ∃ m : ℕ, ∃ ord : Fin m ≃ (Fin n → Fin d × Fin d),
      orderedPairs d n = List.ofFn (fun j => List.ofFn (fun a =>
        ((ord j a).1.val, (ord j a).2.val))) := by
  obtain ⟨m, e, he⟩ := literalTuples_spec (d * d) n
  refine ⟨m, e.trans (Equiv.arrowCongr (Equiv.refl (Fin n)) finProdFinEquiv.symm), ?_⟩
  rw [orderedPairs, he, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  simp only [Function.comp_apply, List.map_ofFn]
  rfl

#print axioms orderedPairs_computable
#print axioms orderedPairs_spec

end Q478.External
