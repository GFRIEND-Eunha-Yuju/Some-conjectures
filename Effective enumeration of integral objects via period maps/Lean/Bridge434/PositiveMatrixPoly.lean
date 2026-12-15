import PositiveMatrixIntegral
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith.Local
open MvPolynomial
namespace Q478.External
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2000

theorem polynomial_subring {F R I : Type} [Field F] [CommRing R] (O : Subring F)
    (f : R →+* O) (x : I → F) (hx : ∀ i, x i ∈ O) (P : MvPolynomial I R) :
    P.eval₂ (O.subtype.comp f) x ∈ O := by
  let y : I → O := fun i => ⟨x i, hx i⟩
  have he : O.subtype (P.eval₂ f y) = P.eval₂ (O.subtype.comp f) x :=
    MvPolynomial.map_eval₂Hom f y O.subtype P
  rw [← he]
  exact (P.eval₂ f y).property

theorem positive_matrix_poly {p : Nat.Primes} {m : ℕ} {I R : Type} [CommRing R]
    (ι : qbar →+* Qpbar p) (f : R →+* qbar) (hf : ∀ c, ‖ι (f c)‖ ≤ 1)
    (x : I → qbar) (hx : ∀ j, ‖ι (x j)‖ ≤ 1)
    (L : Fin m → qbar) (hL : L ≠ 0) (C : Fin m → Fin m → MvPolynomial I R)
    (u : qbar) (hu : ∀ a, u * L a = ∑ b, (C a b).eval₂ f x * L b) :
    ‖ι u‖ ≤ 1 := by
  apply positive_matrix_integral ι L hL (fun a b => (C a b).eval₂ f x) _ u hu
  intro a b
  let O := (integers (Qpbar p)).toSubring
  let g : R →+* O := (ι.comp f).codRestrict O hf
  have he : ι ((C a b).eval₂ f x) = (C a b).eval₂ (ι.comp f) (fun i => ι (x i)) :=
    MvPolynomial.map_eval₂Hom f x ι (C a b)
  rw [he]
  exact polynomial_subring O g (fun i => ι (x i)) hx (C a b)

#print axioms positive_matrix_poly
end Q478.External

