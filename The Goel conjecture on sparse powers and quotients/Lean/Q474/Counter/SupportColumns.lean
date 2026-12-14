import Q474.Geometry.ColumnAC

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective Q474.Geometry Q474.Arithmetic
namespace Q474.Counter
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
attribute [local instance] effective_geometry
set_option synthInstance.maxSize 5000
variable {K α : Type} [Field K] [Fintype α] {k n : ℕ}

def supportColumns (e : (Bool × Option α) ≃ Fin k)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) :
    ∀ i, ↥(p i).coeff.support → MvPolynomial (Fin k) K :=
  fun _ u => MvPolynomial.rename e (torusPolynomial (single u.val 1))

set_option maxHeartbeats 3500000 in
theorem semi_support_columns :
    Can (ALL (α K : Type) [Fintype α] [Field K] [ERep α] [ERep K],
      finData α ⟶ₑ enumField K ⟶ₑ ESCH K U,
      INPUT (k n : ℕ), ALL (e : (Bool × Option α) ≃ Fin k),
      getE (fun i => e i) ⟶ₑ getE (fun i => e.symm i) ⟶ₑ
      INPUT (P : AP K) (t : U ⟶ (orbitAP K e).obj) (j : U ⟶ P.obj)
        (l a b c d : ℕ) (r : Fin a → MvPolynomial (Fin P.n) K)
        (s : Fin b → MvPolynomial (Fin P.n) K) (v : Fin c → MvPolynomial (Fin P.n) K)
        (w : Fin d → MvPolynomial (Fin P.n) K) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)),
      semi (columnAC (orbitAP K e) P t j l r s v w (supportColumns e p))) := by
  eff_intro' α K U k n e P t j l a b c d r s v w p
  eff_have : getE (orbitAP K e)
  · eff_apply orbitAP_data K α k e <;> eff
  eff_have : listAll ((i : Fin n) → ↥(p i).coeff.support)
  · eff_apply can_listAll_pi (Fin n) (fun i => ↥(p i).coeff.support)
    · eff
    · eff_intro i
      eff_apply can_listAll_mem_finset _ (p i).coeff.support <;> eff
  eff_apply semi_columnAC K U (orbitAP K e) P t j l n a b c d r s v w
    (fun i => ↥(p i).coeff.support) (supportColumns e p)
  all_goals try eff
  unfold supportColumns
  eff_have : INPUT (u : Option α → ℤ), getE (MvPolynomial.rename (fun i => e i)
      (torusPolynomial (single u (1 : K))))
  · eff_intro u
    have hp : (∏ _ : Fin 1, single u (1 : K)) = single u 1 := by simp
    rw [← hp]
    eff_apply effective_torus_product_poly α K 1 k (fun _ => single u 1) (fun i => e i) <;> eff
  eff_change getE (fun (i : Fin n) (u : ↥(p i).coeff.support) =>
    MvPolynomial.rename (fun i => e i) (torusPolynomial (single u.val (1 : K))))
  eff

end
end Q474.Counter
