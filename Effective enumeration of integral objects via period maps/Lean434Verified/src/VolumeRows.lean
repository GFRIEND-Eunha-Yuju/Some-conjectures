import VolumeDerivative
import VolumeTwist
import VolumeDetEff

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

def jacRows (d : ℕ) (gs : List Poly) (pairs : List (ℕ × ℕ)) : List (List Poly) :=
  (gs.map fun g => (List.range d).map (fun j => derivativeCode j g)) ++
  (pairs.map fun a => (List.range d).map (fun j => twistCode a.1 a.2 j))

noncomputable def jacCode (d : ℕ) (gs : List Poly) (pairs : List (ℕ × ℕ)) : Poly :=
  detCode d (jacRows d gs pairs)

open Primrec in
theorem jacRows_primrec :
    Primrec (fun x : ℕ × List Poly × List (ℕ × ℕ) => jacRows x.1 x.2.1 x.2.2) := by
  have hd : Primrec (fun t : ℕ × Poly =>
      (List.range t.1).map (fun j => derivativeCode j t.2)) :=
    (list_range.comp fst).list_map (.mk (derivativeCode_primrec.comp snd (snd.comp fst)))
  have ht : Primrec (fun t : ℕ × ℕ × ℕ =>
      (List.range t.1).map (fun j => twistCode t.2.1 t.2.2 j)) :=
    (list_range.comp fst).list_map (.mk (twistCode_primrec.comp
      ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp fst)).pair snd))))
  exact list_append.comp
    ((fst.comp snd).list_map (.mk (hd.comp ((fst.comp fst).pair snd))))
    ((snd.comp snd).list_map (.mk (ht.comp ((fst.comp fst).pair snd))))

theorem jacCode_computable :
    Computable (fun x : ℕ × List Poly × List (ℕ × ℕ) => jacCode x.1 x.2.1 x.2.2) :=
  detCode_computable.comp Computable.fst jacRows_primrec.to_comp

#print axioms jacRows_primrec
#print axioms jacCode_computable

end Q478.External
