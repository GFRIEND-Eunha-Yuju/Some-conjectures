import VolumeDet
import OAI.NumberTheory.EffectiveVojta.ProjectiveEquations

open OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective (decodePoly)

namespace Q478.External

def twistCode (a b j : ℕ) : Poly :=
  [([a], if j = b then [(1, 1)] else []),
   ([b], if j = a then [(-1, 1)] else [])]

open Primrec in
theorem twistCode_primrec :
    Primrec (fun x : ℕ × ℕ × ℕ => twistCode x.1 x.2.1 x.2.2) := by
  unfold twistCode
  exact list_cons.comp
    ((list_cons.comp fst (const [])).pair
      (Primrec.ite (Primrec.eq.comp (snd.comp snd) (fst.comp snd))
        (const [(1, 1)]) (const [])))
    (list_cons.comp
      ((list_cons.comp (fst.comp snd) (const [])).pair
        (Primrec.ite (Primrec.eq.comp (snd.comp snd) fst)
          (const [(-1, 1)]) (const [])))
      (const []))

theorem twistCode_val {k : Type} [Field k] (α : k) {d : ℕ} (a b j : Fin d) :
    (twistCode a.val b.val j.val).val α d =
      Bridge434.Jac.twistRow (MvPolynomial.X : Fin d → MvPolynomial (Fin d) k) a b j := by
  simp only [twistCode, Fin.val_inj, Bridge434.Jac.twistRow, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> simp [Poly.val, decodePoly, Coeff.eval, sub_eq_add_neg]
  all_goals ring

#print axioms twistCode_primrec
#print axioms twistCode_val

end Q478.External
