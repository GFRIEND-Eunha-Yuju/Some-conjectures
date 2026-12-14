import Q473.DepthBridge.ProductRealization

/-! A common geometric input for the prime and fixed-depth arguments. -/

namespace Q473.DepthBridge

open Q473.Limit Q473.Rank Q473.ModelBridge

variable {p : ℕ} [Fact p.Prime] {N I R H T : Type} [Fintype N] [DecidableEq N]
    [Fintype I] [Ring R] [AddCommGroup H] [Ring T]

/-- The geometric conditions refer to the actual product with its quotient.
No small isogeny or index estimate is assumed. -/
def TateQuotient (ρ : R →+* Module.End ℤ H) (b : H ≃ₗ[ℤ] (N → ℤ))
    (S : Set ↥(padicLattice p (I × N))) (k m : ℕ) (T : Type) [Ring T] : Prop :=
  ∃ (Z : Type) (_ : AddCommGroup Z) (_ : Module T Z) (e q q' : T)
    (P : ProductRealization p (I × N) T Z e),
    CornerPair e q q' (p ^ k) ∧
    (∀ n : ℕ, 0 < n →
      {z : Z | e • z = z ∧ n • z = 0}.Finite ∧
      {z : Z | e • z = z ∧ n • z = 0}.ncard ≤ n ^ (2 * m)) ∧
    (∀ u, q • P.first k (levelMap p (I × N) k u) = 0 ↔
      padicLatticeEquiv p (I × N) u ∈ S) ∧
    (∀ t : T, ∃ f : I → I → R, ∀ u i a, (P.act t (u,0)).1 (i,a) =
      ∑ z : I × N, (matrixAction ρ b (f i z.1) a z.2 : ℤ_[p]) * u z)

theorem TateQuotient.toCornerQuotient
    {ρ : R →+* Module.End ℤ H} {b : H ≃ₗ[ℤ] (N → ℤ)}
    {S : Set ↥(padicLattice p (I × N))} {k m : ℕ}
    (h : TateQuotient ρ b S k m T) : CornerQuotient ρ b S k m T := by
  obtain ⟨Z, hZ, hTZ, e, q, q', P, hq, htors, hkernel, hblocks⟩ := h
  letI : AddCommGroup Z := hZ
  letI : Module T Z := hTZ
  refine ⟨Z, hZ, hTZ, e, q, q', tateForward P.act, tateBackward P.act,
    hq, htors, tate_comp P.act e P.proj, ?_, ?_, ?_⟩
  · intro u
    exact (P.forward_kernel_iff hq k (levelMap p (I × N) k u)).symm.trans (hkernel u)
  · intro n x y hn hxy
    exact P.cokernel_card hn hxy (fun a ha => (htors a ha).1)
  · intro n x y _ hxy
    obtain ⟨f, hf⟩ := hblocks (q' * x)
    refine ⟨f, ?_⟩
    intro u i a
    have hu := hf u i a
    rw [map_mul, Module.End.mul_apply, tate_forward_apply P.act P.proj hxy,
      tate_backward_apply P.act P.proj hq] at hu
    exact hu

end Q473.DepthBridge
