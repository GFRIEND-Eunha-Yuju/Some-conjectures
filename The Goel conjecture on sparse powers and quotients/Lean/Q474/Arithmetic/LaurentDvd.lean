import Q474.Arithmetic.LaurentKernel
import Q474.Arithmetic.PresentedDvd
import Q474.Arithmetic.ExternalRoots

/-! A single polynomial ideal detects a tail identity even when a candidate
quotient has extra characteristic roots. -/
namespace Q474.Arithmetic
open MonoidAlgebra

variable {ι Γ K : Type*} [CommGroup Γ] [Fintype ι] [Field K]

theorem laurent_dvd_list (B : Module.Basis ι ℤ (Additive Γ))
    (s : List ι) (hs : ∀ i, i ∈ s)
    (G F : MvPolynomial (Option (Bool × ι)) K) :
    laurentEval (fun i => (B i).toMul) G ∣ laurentEval (fun i => (B i).toMul) F ↔
    F ∈ Ideal.span {x | x ∈ G :: s.map (laurentRelation K)} := by
  apply presented_dvd_list _ (laurentEval_surjective_basis K B)
  rw [laurentEval_ker, laurentIdeal]
  apply congrArg Ideal.span
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_map, hs, true_and]

theorem quotient_ideal_iff [CharZero K] (B : Module.Basis ι ℤ (Additive Γ))
    (s : List ι) (hs : ∀ i, i ∈ s)
    (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    (F D : MvPolynomial (Option (Bool × ι)) K)
    (G : MonoidAlgebra (Polynomial K) Γ) (c : Polynomial K) (hc : c ≠ 0)
    (hG : G = single 1 c * laurentEval (fun i => (B i).toMul) D) (M : ℕ) :
    (∃ H : MonoidAlgebra (Polynomial K) Kˣ, ∀ m : ℕ, M ≤ m →
        c.eval (m : K) * recurrenceEval ((Units.coeHom K).comp χ) m
          (laurentEval (fun i => (B i).toMul) F) =
        recurrenceEval ((Units.coeHom K).comp χ) m G * recurrenceEval (Units.coeHom K) m H)
      ↔ F ∈ Ideal.span {x | x ∈ D :: s.map (laurentRelation K)} :=
  (content_quotient_tail_iff χ hχ _ G _ c hc hG M).trans (laurent_dvd_list B s hs D F)

end Q474.Arithmetic
