import PositiveMatrixSearch
open NumberField OAI.NumberTheory.Transcendence.Arith.Local
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence.Arith Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open MvPolynomial
namespace Positive
noncomputable section
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {a k r n m l : ℕ}

theorem matrix_search_sound (K : IntermediateField ℚ ℂ) [NumberField K] (s : List (𝓞 K))
    (d : ℕ) {w : ℕ} (rel : Fin w → ZeroJoin.Code) (src : Fin k → ZeroJoin.Code)
    (g : Coeff × EqProjective →. Poly) (u v : Eqns k) (coeff : Fin a → qbar) (N n r : ℕ)
    (hd : (NumberField.discr (fieldCodeBase K (List.ofFn coeff))).natAbs ≤ N)
    (hs : ∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
      ¬ ∀ x ∈ s, x ∈ (finPlace K ι).asIdeal)
    (hint : ∀ p : Nat.Primes, N < p.val → ∀ ι : qbar →+* Qpbar p,
      ∀ c, ‖ι (eval₂Hom (Int.castRingHom qbar) coeff c)‖ ≤ 1)
    (α : commonField N (n * Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff)))) (c : Coeff)
    (good : EqProjective → Prop) (sound : ∀ q, good q → AdmissibleTarget _ α c q r)
    (h : MatrixSearch g d rel src coeff n r u v
      (IntermediateField.inclusion (nf_le_qbar (commonField N (n *
        Module.finrank ℚ (fieldCodeBase K (List.ofFn coeff))))) α) c good) :
    GeoTest K s d rel src g u v := by
  obtain ⟨m,l,P,H,C,ht,q,hq,p,hp,hcut⟩ := h
  exact ⟨a,coeff,N,n,m,l,r,hd,hs,hint,Projected.decode P,fun i => Projected.decode (H i),
    C,ht,α,c,q,sound q hq,p,hp,hcut⟩

#print axioms matrix_search_sound
end
end Positive
