import VolumeRows

open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

private theorem row_range_eq_ofFn (d : ℕ) (f : ℕ → Poly) :
    (List.range d).map f = List.ofFn (fun j : Fin d => f j.val) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem jacRows_ofFn {r n : ℕ} (g : Fin r → Poly)
    (I : Fin n → Fin (r+n) × Fin (r+n)) :
    jacRows (r+n) (List.ofFn g) (List.ofFn fun a => ((I a).1.val, (I a).2.val)) =
      List.ofFn (fun i : Fin (r+n) => List.ofFn (fun j : Fin (r+n) =>
        Sum.elim (fun a => derivativeCode j.val (g a))
          (fun b => twistCode (I b).1.val (I b).2.val j.val) (finSumFinEquiv.symm i))) := by
  have hleft (i : Fin r) (h : r ≤ r + n) :
      finSumFinEquiv.symm (Fin.castLE h i) = (Sum.inl i : Fin r ⊕ Fin n) :=
    finSumFinEquiv_symm_apply_castAdd i
  rw [List.ofFn_add]
  simp only [jacRows, List.map_ofFn, Function.comp_def, row_range_eq_ofFn,
    hleft, finSumFinEquiv_symm_apply_natAdd,
    Sum.elim_inl, Sum.elim_inr]

#print axioms jacRows_ofFn

end Q478.External
