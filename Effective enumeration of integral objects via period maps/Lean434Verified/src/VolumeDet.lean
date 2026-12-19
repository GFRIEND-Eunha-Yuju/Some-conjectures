import JacBlocks

open Bridge434.Jac MvPolynomial

namespace Q478.External

variable {k r : Type} [Field k] [Fintype r] [DecidableEq r] {n : ℕ}

noncomputable def jacDet (g : r → MvPolynomial (r ⊕ Fin n) k)
    (I : Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)) : MvPolynomial (r ⊕ Fin n) k :=
  (Matrix.of fun i j : r ⊕ Fin n =>
    Sum.elim (fun a => pderiv j (g a)) (fun b => pairRows X I b j) i).det

theorem jacDet_eval {F : Type} [Field F] [Algebra k F]
    (g : r → MvPolynomial (r ⊕ Fin n) k)
    (I : Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)) (z : r ⊕ Fin n → F) :
    aeval z (jacDet g I) =
      (stack (Matrix.of fun a j => aeval z (pderiv j (g a))) (pairRows z I)).det := by
  rw [jacDet, AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  cases i with
  | inl a => rfl
  | inr b =>
    change aeval z (pairRows (X : r ⊕ Fin n → MvPolynomial (r ⊕ Fin n) k) I b j) =
      pairRows z I b j
    simp only [pairRows, Matrix.of_apply, twistRow, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.single_apply, map_sub, map_mul, aeval_X]
    split_ifs <;> simp

#print axioms jacDet_eval

end Q478.External
