import Q474.Geometry.ColumnAC

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective
namespace Q474.Geometry
open ProjectiveTest AGFrame Symbolic PP
noncomputable section
variable {K : Type} [Field K] {U : SchFT K} {n a b c d : ℕ} {κ : Fin n → Type}

theorem columnAC.field {T P : AP K} {t : U ⟶ T.obj} {j : U ⟶ P.obj} {l : ℕ}
    {r : Fin a → MvPolynomial (Fin P.n) K} {s : Fin b → MvPolynomial (Fin P.n) K}
    {v : Fin c → MvPolynomial (Fin P.n) K} {w : Fin d → MvPolynomial (Fin P.n) K}
    {p : ∀ i, κ i → MvPolynomial (Fin T.n) K}
    (h : columnAC T P t j l r s v w p) (x : U.X.pt K)
    (hx : U.π.pt x = Sp.pt (RingHom.id K)) :
    columnTest l (fun i => (r i).eval (P.atPt (j.hom.pt x)))
      (fun i => (s i).eval (P.atPt (j.hom.pt x)))
      (fun i => (v i).eval (P.atPt (j.hom.pt x)))
      (fun i => (w i).eval (P.atPt (j.hom.pt x)))
      (fun i u => (p i u).eval (T.atPt (t.hom.pt x))) := by
  let σ := algebraMap K (AlgebraicClosure K)
  have hm := h (σ.comp (RingHom.id K))
    ⟨x.map σ,by rw [Scheme.pt.pt_map,hx,Sp.pt_map]⟩
  simp only [pt_val,Scheme.pt.pt_map,AP.atPt_map,← MvPolynomial.eval₂_comp_left,
    Function.comp_apply] at hm
  apply columnTest.reflect σ
  exact hm

end
end Q474.Geometry
