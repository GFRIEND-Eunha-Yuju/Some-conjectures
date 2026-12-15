import VolumeCut
import VolumePairs
import VolumeRelations

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

abbrev JacobianInput := Coeff × EqProjective × ℕ × List Poly

noncomputable def jacBlocks (d n : ℕ) (ps : List Poly) : List (List Poly) :=
  (relationRows ps (d-n)).map fun gs => (orderedPairs d n).map (jacCode d gs)

theorem jacBlocks_computable :
    Computable (fun x : ℕ × ℕ × List Poly => jacBlocks x.1 x.2.1 x.2.2) := by
  let rows : List Poly × ℕ → List (List Poly) := fun z => relationRows z.1 z.2
  let pairs : ℕ × ℕ → List (List (ℕ × ℕ)) := fun z => orderedPairs z.1 z.2
  let code : ℕ × List Poly × List (ℕ × ℕ) → Poly := fun z => jacCode z.1 z.2.1 z.2.2
  have hr := eff_iff_computable.mpr (show Computable rows from relationRows_computable)
  have hp := eff_iff_computable.mpr (show Computable pairs from orderedPairs_computable)
  have hc := eff_iff_computable.mpr (show Computable code from jacCode_computable)
  change Computable (fun x : ℕ × ℕ × List Poly =>
    (rows (x.2.2, x.1 - x.2.1)).map fun gs =>
      (pairs (x.1, x.2.1)).map fun p => code (x.1, gs, p))
  apply eff_iff_computable.mp
  eff

noncomputable def jacInput (c : JacobianInput) : VolumeInput :=
  (c.1, c.2.1, 2 * c.2.2.1, jacBlocks c.2.1.1 c.2.2.1 c.2.2.2)

theorem jacInput_computable : Computable jacInput := by
  have hc : Computable (fun c : JacobianInput => c.1) := Computable.fst
  have hq : Computable (fun c : JacobianInput => c.2.1) :=
    Computable.fst.comp Computable.snd
  have ht : Computable (fun c : JacobianInput => c.2.2) :=
    Computable.snd.comp Computable.snd
  have hn := Computable.fst.comp ht
  have hb := jacBlocks_computable.comp ((Computable.fst.comp hq).pair ht)
  exact hc.pair (hq.pair ((Primrec.nat_mul.to_comp.comp (Computable.const 2) hn).pair hb))

#print axioms jacInput_computable

end Q478.External
