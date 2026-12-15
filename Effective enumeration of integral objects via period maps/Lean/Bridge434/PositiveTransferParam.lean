import JacTransfer

namespace PositiveTransfer
open MvPolynomial
noncomputable section

def «specialize» {K σ τ : Type} [Field K] (a : τ → K)
    (p : MvPolynomial (σ ⊕ τ) K) : MvPolynomial σ K :=
  bind₁ (Sum.elim X (C ∘ a)) p

theorem specialize_eval {K F σ τ : Type} [Field K] [Field F] [Algebra K F]
    (a : τ → K) (p : MvPolynomial (σ ⊕ τ) K) (x : σ → F) :
    aeval x («specialize» a p) = aeval (Sum.elim x (algebraMap K F ∘ a)) p := by
  rw [«specialize», aeval_bind₁]
  have h : (fun i : σ ⊕ τ => aeval x (Sum.elim (X : σ → MvPolynomial σ K) (C ∘ a) i)) =
      Sum.elim x (algebraMap K F ∘ a) := by
    funext i
    cases i <;> simp
  rw [h]

theorem specialize_self {K σ τ : Type} [Field K]
    (a : τ → K) (p : MvPolynomial (σ ⊕ τ) K) (x : σ → K) :
    aeval x («specialize» a p) = aeval (Sum.elim x a) p := by
  exact specialize_eval a p x

end
end PositiveTransfer
