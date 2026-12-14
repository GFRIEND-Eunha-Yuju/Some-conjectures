import Q474.Arithmetic.TorusEmbed
import Q474.Counter.SupportDescent

/-! Read the polynomial coefficients directly from the Laurent embedding.
The exponent at none recovers the degree, and those at some recover the
group element. -/

open Q474.Arithmetic AddMonoidAlgebra
open scoped Classical

namespace Q474.Counter
variable {K α : Type} [Field K] [Fintype α]
local notation "Λ" => Multiplicative (α → ℤ)
local notation "R" => MonoidAlgebra (Polynomial K) Λ

private theorem time_row_eq (a b : Λ) (m n : ℕ) :
    m • Pi.basisFun ℤ (Option α) none + exponentRow a =
        n • Pi.basisFun ℤ (Option α) none + exponentRow b ↔ a = b ∧ m = n := by
  constructor
  · intro h
    constructor
    · apply Multiplicative.toAdd.injective
      funext j
      simpa [exponentRow] using congrFun h (some j)
    · simpa [exponentRow] using congrFun h none
  · rintro ⟨rfl,rfl⟩
    rfl

theorem torusEmbed_coefficient (P : R) (a : Λ) (d : ℕ) :
    (torusEmbed P).coeff (d • Pi.basisFun ℤ (Option α) none + exponentRow a) =
      (P.coeff a).coeff d := by
  refine MonoidAlgebra.induction_linear (motive := fun Q : R =>
    (torusEmbed Q).coeff (d • Pi.basisFun ℤ (Option α) none + exponentRow a) =
      (Q.coeff a).coeff d) P ?_ ?_ ?_
  · simp
  · intro p q hp hq
    simp only [map_add, coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Polynomial.coeff_add, hp,hq]
  intro b p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [MonoidAlgebra.single_add]
    simp only [map_add, coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      Polynomial.coeff_add, hp,hq]
  | monomial n c =>
    have h : torusEmbed (MonoidAlgebra.single b (Polynomial.monomial n c)) =
        single (n • Pi.basisFun ℤ (Option α) none + exponentRow b) c := by
      rw [torusEmbed_single, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
        show ∀ c : K, (singleZeroRingHom (M := Option α → ℤ)) c = single 0 c
          from fun _ => rfl, single_pow, one_pow, single_mul_single, zero_add, mul_one]
    rw [h, coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hb : b = a
    · subst b
      by_cases hn : n = d
      · subst n
        simp
      · simp only [time_row_eq]
        simp [hn,Ne.symm hn,Polynomial.coeff_monomial]
    · simp only [time_row_eq]
      simp [hb,Ne.symm hb]

theorem torusEmbed_support (P : R) (a : Λ) (ha : a ∈ P.coeff.support) :
    ∃ u ∈ (torusEmbed P).coeff.support, u ∘ some = a.toAdd := by
  refine ⟨(P.coeff a).natDegree • Pi.basisFun ℤ (Option α) none + exponentRow a, ?_, ?_⟩
  · rw [Finsupp.mem_support_iff, torusEmbed_coefficient]
    exact Polynomial.leadingCoeff_ne_zero.mpr (Finsupp.mem_support_iff.mp ha)
  · funext j
    simp [exponentRow]

theorem torusEmbed_support_value (g : α → K) (χ : Λ →* K)
    (hχ : ∀ b, χ b = ∏ j, g j ^ b.toAdd j) (P : R) (a : Λ)
    (ha : a ∈ P.coeff.support) :
    ∃ u ∈ (torusEmbed P).coeff.support, χ a = ∏ j, g j ^ u (some j) := by
  obtain ⟨u,hu,he⟩ := torusEmbed_support P a ha
  refine ⟨u,hu,?_⟩
  simp only [hχ, ← he, Function.comp_apply]

theorem torusEmbed_genuine (P : R) (h : 1 < P.coeff.support.card) :
    1 < ((torusEmbed P).coeff.support.image (fun w => w ∘ some)).card := by
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp h
  obtain ⟨u,hu,heu⟩ := torusEmbed_support P a ha
  obtain ⟨v,hv,hev⟩ := torusEmbed_support P b hb
  exact Finset.one_lt_card.mpr ⟨a.toAdd, Finset.mem_image.mpr ⟨u,hu,heu⟩,
    b.toAdd, Finset.mem_image.mpr ⟨v,hv,hev⟩,fun he => hne (Multiplicative.toAdd.injective he)⟩

end Q474.Counter
