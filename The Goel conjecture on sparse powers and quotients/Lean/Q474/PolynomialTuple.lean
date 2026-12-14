import Q474.OrderedError
import Q474.Decision.PrimitivePolys
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Vojta OAI.NumberTheory.EffectiveVojta
open Q474.Decision.FieldCode
namespace Q474
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {n m : ℕ} {P : Patch π} {r : Fin n → X.Raw} {s : Fin m → X.Raw}

def PolynomialTuple (Q : Patch π) {l : ℕ} (t : Fin l → X.Raw)
    (w : Fin l → MvPolynomial (Fin Q.n) K) : Prop :=
  ∀ {F : Type} [Field F] [Algebra K F] (x : X.pt F),
    π.pt x = Sp.pt (algebraMap K F) → x.support ∈ Q.U →
      ∃ u : Fˣ, ∀ i, MvPolynomial.eval₂ (algebraMap K F) (Q.ev x) (w i) = u.val * x.eval (t i)

variable {b : Fin n → MvPolynomial (Fin P.n) K} {c : Fin m → MvPolynomial (Fin P.n) K}

theorem PolynomialTuple.pow (h : PolynomialTuple P r b) (d : ℕ) :
    PolynomialTuple P (fun i => r i ^ d) (fun i => b i ^ d) := by
  intro F _ _ x hx hu
  obtain ⟨u,he⟩ := h x hx hu
  refine ⟨u ^ d,fun i => ?_⟩
  simp only [MvPolynomial.eval₂_pow,he,mul_pow,map_pow,Units.val_pow_eq_pow_val]

theorem PolynomialTuple.tensor (h : PolynomialTuple P r b) (k : PolynomialTuple P s c) :
    PolynomialTuple P (fun i : Fin (n*m) =>
      r (finProdFinEquiv.symm i).1 * s (finProdFinEquiv.symm i).2)
      (fun i => b (finProdFinEquiv.symm i).1 * c (finProdFinEquiv.symm i).2) := by
  intro F _ _ x hx hu
  obtain ⟨u,he⟩ := h x hx hu
  obtain ⟨v,hv⟩ := k x hx hu
  refine ⟨u*v,fun i => ?_⟩
  simp only [MvPolynomial.eval₂_mul,he,hv,map_mul,Units.val_mul]
  ring

theorem PolynomialTuple.encode (h : PolynomialTuple P r b) (a : K) (qs : List Poly)
    (hc : qs.map (fun q => q.val a P.n) = List.ofFn b) :
    TupleLaws (𝟙 X) P a r qs := by
  intro F _ _ x hx hu
  simp only [Scheme.pt.pt_id] at hx hu ⊢
  obtain ⟨u,he⟩ := h x hx hu
  refine ⟨u,?_⟩
  change qs.map (fun q => Poly.eval q (algebraMap K F a) (List.ofFn (P.ev x))) = _
  simp only [Poly.eval_ofFn']
  have H := congrArg (List.map (MvPolynomial.eval₂ (algebraMap K F) (P.ev x))) hc
  simpa only [List.map_map,List.map_ofFn,Function.comp_def,he] using H

end Q474
