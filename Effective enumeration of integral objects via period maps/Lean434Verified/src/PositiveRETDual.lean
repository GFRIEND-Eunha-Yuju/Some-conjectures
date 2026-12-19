import Mathlib

open scoped TensorProduct
namespace Positive
noncomputable section
variable {A B G : Type} [CommRing A] [CommRing B] [Algebra A B] [Group G] [Fintype G]
    (σ : G →* (B ≃ₐ[A] B))

def ret_proj (g : G) : (B ⊗[A] B) →ₐ[B] B :=
  AlgHom.liftEquiv A B B B (σ g).toAlgHom

@[simp] theorem ret_proj_apply (g : G) (x y : B) :
    ret_proj σ g (x ⊗ₜ[A] y) = x * σ g y := rfl

variable {ι : Type} [Fintype ι] (b c : ι → B) (t : B →ₗ[A] A)
    (ht : ∀ x, algebraMap A B (t x) = ∑ g, σ g x)

include ht in
theorem ret_dual [DecidableEq G]
    (h : ∀ g, ∑ i, b i * σ g (c i) = if g = 1 then 1 else 0) (x : B) :
    ∑ i, t (c i * x) • b i = x := by
  simp only [Algebra.smul_def, ht, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ g, (∑ i, b i * σ g (c i)) * σ g x := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun i _ => by ring
    _ = x := by simp [h, ite_mul]

include ht in
theorem ret_reconstruct (hd : ∀ x : B, ∑ i, t (c i * x) • b i = x)
    (z : B ⊗[A] B) :
    ∑ i, (∑ g, σ g (c i) * ret_proj σ g z) ⊗ₜ[A] b i = z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, mul_add, Finset.sum_add_distrib, TensorProduct.add_tmul, hx, hy]
  | tmul x y =>
    have he (i : ι) : ∑ g, σ g (c i) * ret_proj σ g (x ⊗ₜ[A] y) =
        t (c i * y) • x := by
      rw [Algebra.smul_def, ht, Finset.sum_mul]
      exact Finset.sum_congr rfl fun g _ => by rw [map_mul, ret_proj_apply]; ring
    simp only [he, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, hd]

end
end Positive
