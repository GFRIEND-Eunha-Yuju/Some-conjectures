import Q474.Counter.SupportColumns
import Q474.Geometry.ColumnField
open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory AddMonoidAlgebra
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.Transcendence.Arith Q474.Geometry
namespace Q474.Counter
open ProjectiveTest AGFrame
open scoped Classical
noncomputable section
variable {K α : Type} [Field K] [Fintype α] {k n : ℕ}

theorem supportColumns_eval (e : (Bool × Option α) ≃ Fin k)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    {F : Type} [Field F] (ρ : K →+* F) (z : (orbitAP K e).obj.X.pt F)
    (hz : (orbitAP K e).obj.π.pt z = Sp.pt ρ) (i : Fin n) (u : ↥(p i).coeff.support) :
    (supportColumns e p i u).eval₂ ρ ((orbitAP K e).atPt z) =
      ((orbitIso K e).hom.pt z).toRingHom (single u.val 1) := by
  have h := orbitIso_eval e z (torusPolynomial (single u.val (1 : K)))
  rw [torusPresentation_polynomial,hz,Sp.toRingHom_pt] at h
  exact h.symm

set_option maxHeartbeats 1600000 in
theorem support_column_height [NumberField K] {U : SchFT K}
    (e : (Bool × Option α) ≃ Fin k) (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (hp : ∀ i, p i ≠ 0) (P : AP K) (t : U ⟶ (orbitAP K e).obj) (j : U ⟶ P.obj)
    {a b c d l : ℕ} (r : Fin a → MvPolynomial (Fin P.n) K)
    (s : Fin b → MvPolynomial (Fin P.n) K) (v : Fin c → MvPolynomial (Fin P.n) K)
    (w : Fin d → MvPolynomial (Fin P.n) K)
    (h : columnAC (orbitAP K e) P t j l r s v w (supportColumns e p))
    (x : U.X.pt K) (hx : U.π.pt x = Sp.pt (RingHom.id K))
    (hr : (fun i => (r i).eval (P.atPt (j.hom.pt x))) ≠ 0)
    (hs : (fun i => (s i).eval (P.atPt (j.hom.pt x))) ≠ 0)
    (hv : (fun i => (v i).eval (P.atPt (j.hom.pt x))) ≠ 0)
    (hw : (fun i => (w i).eval (P.atPt (j.hom.pt x))) ≠ 0) :
    (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
      ((t.hom ≫ (orbitIso K e).hom).pt x).toRingHom (single u.val 1))) ≤
      (l : ℝ) * (projectiveHeight (fun i => (r i).eval (P.atPt (j.hom.pt x))) -
        projectiveHeight (fun i => (s i).eval (P.atPt (j.hom.pt x)))) +
      (projectiveHeight (fun i => (v i).eval (P.atPt (j.hom.pt x))) -
        projectiveHeight (fun i => (w i).eval (P.atPt (j.hom.pt x)))) := by
  have : ∀ i, Nonempty ↥(p i).coeff.support := by
    intro i
    apply Finset.nonempty_coe_sort.mpr
    exact Finsupp.support_nonempty_iff.mpr (fun he => hp i (by ext; simp [he]))
  have hh := h.field x hx
  have he (i : Fin n) (u : ↥(p i).coeff.support) :
      (supportColumns e p i u).eval ((orbitAP K e).atPt (t.hom.pt x)) =
      ((t.hom ≫ (orbitIso K e).hom).pt x).toRingHom (single u.val 1) :=
    supportColumns_eval e p (RingHom.id K) _ (by rw [t.pt_over,hx]) i u
  simp only [he] at hh
  refine column_height hr hs hv hw ?_ hh
  intro i u
  apply IsUnit.ne_zero
  apply IsUnit.map
  refine ⟨⟨single u.val (1 : K),single (-u.val) 1,?_,?_⟩,rfl⟩
  · rw [single_mul_single,add_neg_cancel,mul_one]; rfl
  · rw [single_mul_single,neg_add_cancel,mul_one]; rfl

end
end Q474.Counter
