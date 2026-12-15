import VolumeRowLists
import VolumeMatrix
import VolumeRename

open MvPolynomial Bridge434.Jac OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option maxHeartbeats 2400000

def volumeIndex {r n d : ℕ} (hd : r+n = d) : Fin r ⊕ Fin n ≃ Fin d :=
  finSumFinEquiv.trans (finCongr hd)

theorem jacCode_val {k : Type} [Field k] [CharZero k] (α : k)
    {r n d : ℕ} (hd : r+n = d) (g : Fin r → Poly)
    (I : Fin n → Fin d × Fin d) :
    (jacCode d (List.ofFn g) (List.ofFn fun a => ((I a).1.val, (I a).2.val))).val α d =
      rename (volumeIndex hd)
        (jacDet (fun a => rename (volumeIndex hd).symm ((g a).val α d))
          (fun b => ((volumeIndex hd).symm (I b).1, (volumeIndex hd).symm (I b).2))) := by
  subst d
  let ρ : Fin r ⊕ Fin n ≃ Fin (r+n) := volumeIndex (r := r) (n := n) rfl
  let a : Matrix (Fin (r+n)) (Fin (r+n)) Poly :=
    Matrix.of fun i j => Sum.elim (fun l => derivativeCode j.val (g l))
      (fun b => twistCode (I b).1.val (I b).2.val j.val) (ρ.symm i)
  rw [jacCode, jacRows_ofFn]
  refine (detCode_val α (r+n) (r+n) a).trans ?_
  rw [jacDet, AlgHom.map_det]
  conv_lhs => rw [← Matrix.det_reindex_self ρ.symm]
  apply congrArg Matrix.det
  ext i j : 1
  change (Sum.elim (fun l => derivativeCode (ρ j).val (g l))
    (fun b => twistCode (I b).1.val (I b).2.val (ρ j).val)
      (ρ.symm (ρ i))).val α (r+n) = _
  rw [ρ.symm_apply_apply]
  cases i with
  | inl l =>
    exact (derivativeCode_val α (ρ j) (g l)).trans
      (derivative_rename_equiv ρ ((g l).val α (r+n)) j).symm
  | inr b =>
    have h := twist_rename_equiv (k := k) ρ (ρ.symm (I b).1) (ρ.symm (I b).2) j
    rw [ρ.apply_symm_apply, ρ.apply_symm_apply] at h
    exact (twistCode_val α (I b).1 (I b).2 (ρ j)).trans h.symm

#print axioms jacCode_val

end Q478.External
