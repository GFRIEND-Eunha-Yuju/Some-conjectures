import Mathlib

namespace Bridge434.Jac

noncomputable section

open MvPolynomial

variable {K L σ r n : Type*} [Field K] [Field L] [Algebra K L] [DecidableEq σ]

def twistPoly (a b j : σ) : MvPolynomial σ K :=
  X a * (if j = b then 1 else 0) - X b * (if j = a then 1 else 0)

theorem aeval_twistPoly (x : σ → L) (a b j : σ) :
    aeval x (twistPoly (K := K) a b j) =
      (x a • (Pi.single b 1 : σ → L) - x b • (Pi.single a 1 : σ → L)) j := by
  simp only [twistPoly, map_sub, map_mul, aeval_X, apply_ite, map_one, map_zero,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> rfl

variable (e : σ ≃ r ⊕ n) (g : r → MvPolynomial σ K) (a : σ) (b : n → σ)

def outputMatrix : Matrix σ σ (MvPolynomial σ K) :=
  Matrix.of fun i => Sum.elim
    (fun k j => pderiv j (g k))
    (fun k => twistPoly a (b k)) (e i)

def outputValue (x : σ → L) : Matrix σ σ L :=
  Matrix.of fun i => Sum.elim
    (fun k j => aeval x (pderiv j (g k)))
    (fun k => x a • (Pi.single (b k) 1 : σ → L) -
      x (b k) • (Pi.single a 1 : σ → L)) (e i)

theorem outputValue_inl (x : σ → L) (i : r) :
    outputValue e g a b x (e.symm (.inl i)) = fun j => aeval x (pderiv j (g i)) := by
  funext j
  simp [outputValue]

theorem outputValue_inr (x : σ → L) (i : n) :
    outputValue e g a b x (e.symm (.inr i)) =
      x a • (Pi.single (b i) 1 : σ → L) - x (b i) • (Pi.single a 1 : σ → L) := by
  funext j
  simp [outputValue]

variable [Fintype σ]

theorem aeval_outputMatrix (x : σ → L) :
    (aeval x).mapMatrix (outputMatrix e g a b) = outputValue e g a b x := by
  ext i j
  change aeval x (outputMatrix e g a b i j) = outputValue e g a b x i j
  simp only [outputMatrix, outputValue, Matrix.of_apply]
  cases e i with
  | inl k => rfl
  | inr k => exact aeval_twistPoly (K := K) x a (b k) j

def outputPoly : MvPolynomial σ K := (outputMatrix e g a b).det

theorem aeval_outputPoly (x : σ → L) :
    aeval x (outputPoly e g a b) = (outputValue e g a b x).det := by
  rw [outputPoly, AlgHom.map_det, aeval_outputMatrix]

end

end Bridge434.Jac
