import Base408
namespace Q408
open Equiv Equiv.Perm Matrix
private theorem signA {n : ℕ} (f : Perm (Fin n)) :
    sign f = signAux f := by
  suffices ∀ s : Multiset (Fin n), ∀ h : ∀ x, x ∈ s, signAux3 f h = signAux f from
    this _ Finset.mem_univ
  intro s
  induction s using Quotient.inductionOn with
  | _ l =>
    intro h
    change signAux2 l f = signAux f
    exact (signAux_eq_signAux2 l f (Equiv.refl _) fun x _ => h x).symm

private theorem signR (r : ℕ) :
    sign (Fin.revPerm (n := 2*r+1)) = (-1 : ℤˣ)^r := by
  rw [signA, signAux]
  trans ∏ _x ∈ finPairsLT (2*r+1), (-1 : ℤˣ)
  · refine Finset.prod_congr rfl fun x hx => if_pos ?_
    have h := mem_finPairsLT.mp hx
    change x.1.rev ≤ x.2.rev
    rw [Fin.le_def, Fin.val_rev, Fin.val_rev]
    omega
  rw [Finset.prod_const]
  have hc : (finPairsLT (2*r+1)).card = r * (2*r+1) := by
    rw [finPairsLT, Finset.card_sigma]
    simp only [Finset.card_attachFin, Finset.card_range]
    rw [← Finset.sum_range fun i => i, Finset.sum_range_id]
    simp only [Nat.add_sub_cancel]
    rw [show (2*r+1)*(2*r) = r*(2*r+1)*2 by ring, Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rw [hc, pow_mul, pow_add, pow_mul, pow_one, sq]
  simp

theorem minor (r : ℕ) (a : ℤ → ℚ) (n : ℤ) : (Matrix.of fun i j : Fin (2*r+1) => a (n+2*r-i.val-j.val)).det = (-1 : ℚ)^r * (T r a n).adjugate (Fin.last _) (Fin.last _) := by
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  have e := det_permute Fin.revPerm ((T r a n).submatrix Fin.castSucc Fin.castSucc)
  rw [signR] at e
  push_cast at e
  rw [← e]
  congr 1
  ext i j
  simp only [T, Matrix.of_apply, submatrix_apply, id_eq, Fin.val_castSucc]
  change a _ = a (n + (i.rev.val : ℤ) - j.val)
  rw [Fin.val_rev]
  congr 1
  omega
end Q408
