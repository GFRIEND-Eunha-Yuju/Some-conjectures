import Mathlib

open scoped TensorProduct
open Algebra.FormallyUnramified
namespace Q478.External

variable {R S D k : Type} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S]
  [CommRing D] [IsDomain D] [Algebra R D] [CommRing k] [Nontrivial k]

theorem arrow_rigidity (φ ψ : S →ₐ[R] D) (r : D →+* k)
    (h : ∀ s, r (φ s) = r (ψ s)) : φ = ψ := by
  let P := Algebra.TensorProduct.productMap φ ψ
  have eq (t : S ⊗[R] S) : r (P t) = r (φ (Algebra.TensorProduct.lmul' R t)) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      change r (φ x * ψ y) = r (φ (x * y))
      rw [map_mul, map_mul φ, map_mul, h y]
    | add a b ha hb => simp only [map_add, ha, hb]
  have hn : P (elem R S) ≠ 0 := by
    intro hz
    have he := eq (elem R S)
    rw [hz, map_zero, lmul_elem, map_one, map_one] at he
    exact zero_ne_one he
  ext s
  have hs := congrArg P (one_tmul_mul_elem (R := R) s)
  rw [map_mul, map_mul] at hs
  apply mul_right_cancel₀ hn
  change φ 1 * ψ s * _ = φ s * ψ 1 * _ at hs
  simpa only [map_one, one_mul, mul_one] using hs.symm

theorem arrow_fixed (φ : S →ₐ[R] D) (r : D →+* k) (σ : D ≃ₐ[R] D)
    (h : ∀ x, r (σ x) = r x) : ∀ s, σ (φ s) = φ s := by
  have he := arrow_rigidity (σ.toAlgHom.comp φ) φ r (fun s => h (φ s))
  exact fun s => DFunLike.congr_fun he s

#print axioms arrow_fixed
end Q478.External

