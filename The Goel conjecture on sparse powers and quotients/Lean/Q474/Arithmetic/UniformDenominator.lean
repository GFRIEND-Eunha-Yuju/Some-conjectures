import Q474.Decision.LaurentUFD
import Q474.Arithmetic.ClearPrime

/-! One inverted element suffices in any finite number of variables.
Its powers clear an arbitrary Laurent polynomial. -/
namespace Q474.Arithmetic
open Q474.Decision AddMonoidAlgebra
open scoped Classical
noncomputable section

variable {R ι : Type} [CommRing R] [Fintype ι]

def shiftPolynomial (R ι : Type) [CommRing R] [Fintype ι] : MvPolynomial ι R :=
  single (Finsupp.equivFunOnFinite.symm (fun _ => (1 : ℕ))) 1

theorem shiftPolynomial_image :
    laurentMap R ι (shiftPolynomial R ι) = single (fun _ => (1 : ℤ)) 1 := by
  rw [shiftPolynomial,laurentMap_single]
  have h : polynomialWeights ι (Finsupp.equivFunOnFinite.symm fun _ => 1) =
      (fun _ => (1 : ℤ)) := by
    ext i
    change ((1 : ℕ) : ℤ) = 1
    simp
  rw [h]

theorem shiftPolynomial_unit : IsUnit (laurentMap R ι (shiftPolynomial R ι)) := by
  rw [shiftPolynomial_image]
  refine isUnit_iff_exists_inv.mpr ⟨single (-(fun _ => (1 : ℤ))) 1,?_⟩
  rw [single_mul_single,add_neg_cancel,mul_one,← one_def]

theorem shiftPolynomial_den (x : AddMonoidAlgebra R (ι → ℤ)) :
    ∃ (d : ℕ) (p : MvPolynomial ι R),
      x * laurentMap R ι (shiftPolynomial R ι) ^ d = laurentMap R ι p := by
  let d := x.coeff.support.sup fun u => Finset.univ.sup fun i => (u i).natAbs
  refine ⟨d,?_⟩
  suffices x * laurentMap R ι (shiftPolynomial R ι) ^ d ∈ (laurentMap R ι).range by
    obtain ⟨p,hp⟩ := this
    exact ⟨p,hp.symm⟩
  rw [shiftPolynomial_image,← sum_coeff_single x,Finsupp.sum,Finset.sum_mul]
  apply Subring.sum_mem
  intro u hu
  rw [single_pow,single_mul_single,one_pow,mul_one]
  let v : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (u i + d).toNat
  have he : polynomialWeights ι v = u + d • (fun _ => (1 : ℤ)) := by
    funext i
    have h : (u i).natAbs ≤ d := by
      apply le_trans _ (Finset.le_sup (f := fun w : ι → ℤ =>
        Finset.univ.sup fun j => (w j).natAbs) hu)
      exact Finset.le_sup (f := fun j => (u j).natAbs) (Finset.mem_univ i)
    rw [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,mul_one]
    change ((u i + d).toNat : ℤ) = u i + d
    omega
  refine ⟨single v (x.coeff u),?_⟩
  rw [laurentMap_single,he]

theorem laurentMap_prime {p : MvPolynomial ι R}
    (hp : Prime p) (hn : ¬ p ∣ shiftPolynomial R ι) :
    Prime (laurentMap R ι p) :=
  clear_prime _ _ laurentMap_injective shiftPolynomial_den shiftPolynomial_unit hp hn

end
end Q474.Arithmetic
