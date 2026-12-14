import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Q474.Arithmetic.PrimeObstruction
import Q474.Arithmetic.ExternalRoots

/-! A genuinely exponential factor cannot divide a pure polynomial.
The proof uses two uniquely represented products in the supports. -/
namespace Q474.Arithmetic
open MonoidAlgebra

variable {R Γ : Type*} [CommRing R] [IsDomain R] [CommGroup Γ] [TwoUniqueProds Γ]

theorem genuine_not_dvd_single (P : MonoidAlgebra R Γ)
    (hp : 1 < P.coeff.support.card) (γ : Γ) (c : R) (hc : c ≠ 0) :
    ¬ P ∣ single γ c := by
  classical
  rintro ⟨H, h⟩
  have hn : H ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact hc (single_eq_zero.mp h)
  have hn' : 0 < H.coeff.support.card :=
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr
      (fun he => hn (MonoidAlgebra.coeff_eq_zero.mp he)))
  have hcard : 1 < P.coeff.support.card * H.coeff.support.card :=
    Nat.one_lt_mul_iff.mpr ⟨by omega, hn', Or.inl hp⟩
  obtain ⟨⟨a,b⟩, hab, ⟨x,y⟩, hxy, hne, h1, h2⟩ :=
    TwoUniqueProds.uniqueMul_of_one_lt_card hcard
  have only (i j : Γ) (hij : (i,j) ∈ P.coeff.support ×ˢ H.coeff.support)
      (hunique : UniqueMul P.coeff.support H.coeff.support i j) : i * j = γ := by
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
    have hnz : (P * H).coeff (i * j) ≠ 0 := by
      rw [coeff_mul_mul_of_uniqueMul hunique]
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)
    by_contra hne'
    rw [← h] at hnz
    exact hnz (by simp [Ne.symm hne'])
  obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
  have heq : x * y = a * b := (only x y hxy h2).trans (only a b hab h1).symm
  obtain ⟨hxa, hyb⟩ := h1 hx hy heq
  exact hne (Prod.ext hxa.symm hyb.symm)

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι]

theorem no_external_polynomial_multiplier
    (χ : Γ →* Kˣ) (hχ : Function.Injective χ)
    (p : ι → MonoidAlgebra (Polynomial K) Γ) (f g : ι → ℕ)
    (a u C : MonoidAlgebra (Polynomial K) Γ) (hu : IsUnit u)
    (hp : ∀ i, Prime (p i)) (ha : ∀ i, ¬ p i ∣ a)
    (hrest : ∀ i j, j ≠ i → ¬ p i ∣ p j)
    (hgenuine : ∀ i, 1 < (p i).coeff.support.card)
    (h : ¬ (u * ∏ i, p i ^ g i) ∣ (a * ∏ i, p i ^ f i))
    (q : Polynomial K) (hq : q ≠ 0) (M : ℕ) :
    ¬ ∃ H : MonoidAlgebra (Polynomial K) Kˣ, ∀ m : ℕ, M ≤ m →
      q.eval (m : K) * recurrenceEval ((Units.coeHom K).comp χ) m (a * ∏ i, p i ^ f i) =
        recurrenceEval ((Units.coeHom K).comp χ) m (C * (u * ∏ i, p i ^ g i)) *
          recurrenceEval (Units.coeHom K) m H := by
  rintro ⟨H, hH⟩
  have hnot := hadamard_no_multiplier_of_not_dvd p f g a u C (single 1 q) hu hp ha hrest
    (fun i => genuine_not_dvd_single _ (hgenuine i) _ _ hq) h 1
  rw [pow_one] at hnot
  apply hnot
  apply quotient_tail_descent χ hχ _ _ H M
  intro m hm
  rw [map_mul]
  have he : recurrenceEval ((Units.coeHom K).comp χ) m (single (1 : Γ) q) =
      q.eval (m : K) := by
    unfold recurrenceEval
    rw [orbitEval_single, map_one, one_pow, mul_one]
    rfl
  rw [he]
  exact hH m hm

end Q474.Arithmetic
