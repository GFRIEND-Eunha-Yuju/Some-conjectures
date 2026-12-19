import DimMinorList
import VolumeDetEff

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

open Primrec in
private theorem minorCode_eff :
    Computable (fun x : List Poly × List ℕ => minorCode x.1 x.2) := by
  have hd : Primrec (fun t : List ℕ × Poly =>
      t.1.map fun j => derivativeCode j t.2) :=
    fst.list_map (.mk (derivativeCode_primrec.comp snd (snd.comp fst)))
  have hm : Primrec (fun x : List Poly × List ℕ =>
      x.1.map fun p => x.2.map fun j => derivativeCode j p) :=
    fst.list_map (.mk (hd.comp ((snd.comp fst).pair snd)))
  have hl : Computable (fun x : List Poly × List ℕ => x.1.length) := by
    apply eff_iff_computable.mp
    eff
  exact detCode_computable.comp hl hm.to_comp

theorem minorList_computable :
    Computable (fun x : ℕ × ℕ × List Poly => minorList x.1 x.2.1 x.2.2) := by
  let rows : List Poly × ℕ → List (List Poly) := fun z => relationRows z.1 z.2
  let cols : ℕ × ℕ → List (List ℕ) := fun z => literalTuples z.1 z.2
  let code : List Poly × List ℕ → Poly := fun z => minorCode z.1 z.2
  have hr := eff_iff_computable.mpr (show Computable rows from relationRows_computable)
  have ht := eff_iff_computable.mpr (show Computable cols from literalTuples_computable)
  have hc := eff_iff_computable.mpr (show Computable code from minorCode_eff)
  change Computable (fun x : ℕ × ℕ × List Poly =>
    (rows (x.2.2, x.2.1)).flatMap fun gs =>
      (cols (x.1, x.2.1)).map fun js => code (gs, js))
  apply eff_iff_computable.mp
  eff

#print axioms minorList_computable

end Q478.External
