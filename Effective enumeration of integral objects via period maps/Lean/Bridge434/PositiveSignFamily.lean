import PositiveSignResolve
import PositiveSignExp

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false

theorem sign_family [Resolution] {U X : Scheme.{0}} (j : U ⟶ X) [IsOpenImmersion j]
    (f : X ⟶ Sp ℂ) [IsProjective f] [Smooth (j ≫ f)]
    {κ τ : Type} [Fintype κ] [Finite τ] (D : κ → X.IdealSheafData)
    (hD : ∀ k, (D k).comap j = ⊤) (w : τ → κ → ℤ) :
    ∃ (M : Resolution.Model (j ≫ f)) (p : M.Y ⟶ X), M.j ≫ p = j ∧
      p ≫ f = M.π ∧ IsProjective M.π ∧
      ∀ (x : M.Y) (a : Fin M.n → M.Y.Os x) (n : κ → Fin M.n → ℕ),
        (∀ i, (M.V i).stalk x = Ideal.span {a i}) →
        (∀ k, ((D k).comap p).stalk x = Ideal.span {∏ i, a i ^ n k i}) →
        ∀ t, (∀ i, x ∈ (M.V i).support → 0 ≤ ∑ k, w t k * (n k i : ℤ)) ∨
          (∀ i, x ∈ (M.V i).support → (∑ k, w t k * (n k i : ℤ)) ≤ 0) := by
  let P (v : κ → ℤ) := ∏ k, D k ^ (v k).toNat
  have ht (v : κ → ℤ) : (P v).comap j = ⊤ := by
    unfold P
    rw [comap_prod]
    simp only [comap_pow,hD,← one_eq_top,one_pow,Finset.prod_const_one]
  obtain ⟨M,p,hj,hf,hp,hc⟩ := sign_resolve j f (fun t => P (w t))
    (fun t => P (-w t)) (fun _ => ht _) (fun _ => ht _)
  refine ⟨M,p,hj,hf,hp,?_⟩
  intro x a n ha hn t
  refine sign_of_stalk_products (I := fun k => (D k).comap p) (n := n)
    (M.snc.sncAt x) ha hn (w t) ?_
  simpa only [P,comap_prod,comap_pow,stalk_prod,stalk_pow,Pi.neg_apply] using hc t x

end Positive
