import VolumeCoeff
import OAI.NumberTheory.Transcendence.Eff.ListOps

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 1600000

noncomputable def polyMul (a b : Poly) : Poly :=
  a.flatMap fun x => b.map fun y => (x.1 ++ y.1, coeffMul x.2 y.2)

theorem polyMul_computable : Computable₂ polyMul := by
  let mul : Coeff × Coeff → Coeff := fun z => coeffMul z.1 z.2
  have hm : Computable mul := coeffMul_computable
  have h := eff_iff_computable.mpr hm
  change Computable (fun z : Poly × Poly =>
    z.1.flatMap fun x => z.2.map fun y => (x.1 ++ y.1, mul (x.2, y.2)))
  apply eff_iff_computable.mp
  eff

private theorem termMul_val {K : Type} [Field K] [CharZero K]
    (x : List ℕ × Coeff) (b : Poly) (α : K) (n : ℕ) :
    Poly.val (b.map fun y => (x.1 ++ y.1, coeffMul x.2 y.2)) α n =
      Poly.val [x] α n * b.val α n := by
  induction b with
  | nil => simp [Poly.val, decodePoly]
  | cons y ys ih =>
    simp only [Poly.val, decodePoly, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, List.map_append, List.prod_append, coeffMul_eval,
      map_mul] at ih ⊢
    rw [ih]
    ring

theorem polyMul_val {K : Type} [Field K] [CharZero K] (a b : Poly) (α : K) (n : ℕ) :
    (polyMul a b).val α n = a.val α n * b.val α n := by
  induction a with
  | nil => simp [polyMul, Poly.val, decodePoly]
  | cons x xs ih =>
    have h := termMul_val x b α n
    simp only [polyMul, List.flatMap_cons, Poly.val, decodePoly, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at h ih ⊢
    rw [h, ih, add_mul]

#print axioms polyMul_computable
#print axioms polyMul_val

end Q478.External
