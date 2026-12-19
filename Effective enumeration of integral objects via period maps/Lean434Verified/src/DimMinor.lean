import VolumeMatrix
import VolumeDerivative
import JacMinor

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

noncomputable def minorCode (gs : List Poly) (cols : List ℕ) : Poly :=
  detCode gs.length (gs.map fun p => cols.map (fun j => derivativeCode j p))

theorem minorCode_val {K : Type} [Field K] [CharZero K] (α : K) {r d : ℕ}
    (g : Fin r → Poly) (a : Fin r → Fin d) :
    (minorCode (List.ofFn g) (List.ofFn fun j => (a j).val)).val α d =
      Bridge434.Jac.minorPoly (fun j => (g j).val α d) id a := by
  let M : Matrix (Fin r) (Fin r) Poly :=
    Matrix.of fun i j => derivativeCode (a j).val (g i)
  simp only [minorCode, List.length_ofFn, List.map_ofFn, Function.comp_def]
  change (detCode r (List.ofFn fun i => List.ofFn (M i))).val α d = _
  rw [detCode_val, Bridge434.Jac.minorPoly]
  apply congrArg Matrix.det
  ext i j : 1
  exact derivativeCode_val α (a j) (g i)

#print axioms minorCode_val

end Q478.External
