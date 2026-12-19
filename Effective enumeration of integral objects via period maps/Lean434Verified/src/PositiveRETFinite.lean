import PositiveRETCRT
import PositiveRETDual
import PositiveRETProjective
import PositiveRETTrace
import PositiveRETDescent

open scoped TensorProduct
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem ret_finite_etale {A B G : Type} [CommRing A] [CommRing B] [Algebra A B]
    [Group G] [Fintype G] (σ : G →* (B ≃ₐ[A] B))
    (hinj : Function.Injective (algebraMap A B))
    (hfix : ∀ x : B, (∀ g, σ g x = x) → ∃ a : A, algebraMap A B a = x)
    (hu : IsUnit (Fintype.card G : A))
    (h : Pairwise fun i j => IsCoprime (RingHom.ker (ret_proj σ i).toRingHom)
      (RingHom.ker (ret_proj σ j).toRingHom)) :
    Module.Finite A B ∧ Algebra.Etale A B := by
  classical
  obtain ⟨⟨t, ht⟩, s, hs⟩ := ret_trace σ hinj hfix hu
  have hsur := ret_crt (ret_proj σ) h
  obtain ⟨z, hz⟩ := hsur (fun g => if g = 1 then 1 else 0)
  obtain ⟨ι, hι, b, c, rfl⟩ := ret_tensor_sum z
  have hδ (g : G) : ∑ i, b i * σ g (c i) = if g = 1 then 1 else 0 := by
    simpa only [map_sum, ret_proj_apply] using congrFun hz g
  have hd := ret_dual σ b c t ht hδ
  obtain ⟨hfin, hflat⟩ := ret_projective b
    (fun i => t.comp (LinearMap.mul A B (c i))) hd s hs
  let p : (B ⊗[A] B) →ₐ[B] (G → B) := Pi.algHom B _ (ret_proj σ)
  have hp : Function.Injective p := by
    intro x y e
    have he (g : G) : ret_proj σ g x = ret_proj σ g y := congrFun e g
    exact (ret_reconstruct σ b c t ht hd x).symm.trans (by
      simp only [he]
      exact ret_reconstruct σ b c t ht hd y)
  exact ⟨hfin, ret_descent (AlgEquiv.ofBijective p ⟨hp, hsur⟩)⟩

#print axioms ret_finite_etale
end Positive
