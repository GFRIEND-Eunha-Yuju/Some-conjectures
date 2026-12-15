import ArrowRigidity
open scoped TensorProduct
open Algebra.FormallyUnramified
namespace Q478.External
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
set_option maxHeartbeats 2500000

theorem tensor_finite_sum (t : S ⊗[R] S) :
    ∃ (n : ℕ) (a b : Fin n → S), t = ∑ i, a i ⊗ₜ[R] b i := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0,fun _ => 0,fun _ => 0,by simp⟩
  | tmul a b => exact ⟨1,fun _ => a,fun _ => b,by simp⟩
  | add x y hx hy =>
    obtain ⟨n,a,b,rfl⟩ := hx
    obtain ⟨m,c,d,rfl⟩ := hy
    refine ⟨n+m,Fin.append a c,Fin.append b d,?_⟩
    rw [Fin.sum_univ_add]
    simp

theorem positive_diagonal (R S : Type) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.FormallyUnramified R S] [Algebra.EssFiniteType R S] :
    ∃ (n : ℕ) (a b : Fin n → S), ∀ (D : Type) [CommRing D] [IsDomain D] [Algebra R D],
      ∀ φ ψ : S →ₐ[R] D, (φ = ψ → ∑ i, φ (a i) * ψ (b i) = 1) ∧
        (φ ≠ ψ → ∑ i, φ (a i) * ψ (b i) = 0) := by
  obtain ⟨n,a,b,h⟩ := tensor_finite_sum (elem R S)
  refine ⟨n,a,b,?_⟩
  intro D _ _ _ φ ψ
  constructor
  · rintro rfl
    have he := congrArg φ (lmul_elem (R := R) (S := S))
    rw [h,map_sum,map_sum,map_one] at he
    change ∑ i, φ (a i * b i) = 1 at he
    simpa only [map_mul] using he
  intro hne
  let P := Algebra.TensorProduct.productMap φ ψ
  have hz : P (elem R S) = 0 := by
    by_contra hn
    apply hne
    ext s
    have hs := congrArg P (one_tmul_mul_elem (R := R) s)
    rw [map_mul,map_mul] at hs
    apply mul_right_cancel₀ hn
    change φ 1 * ψ s * _ = φ s * ψ 1 * _ at hs
    simpa only [map_one,one_mul,mul_one] using hs.symm
  rw [h,map_sum] at hz
  exact hz

#print axioms positive_diagonal
end Q478.External

