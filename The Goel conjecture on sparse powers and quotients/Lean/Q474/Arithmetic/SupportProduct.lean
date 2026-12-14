import Q474.Arithmetic.OmittedMass

/-! Control a root of the product without assuming noncancellation at a vertex. -/
open OAI.NumberTheory.Transcendence.Arith Finset
namespace Q474.Arithmetic
variable {K Γ : Type*} [Field K] [CommGroup Γ]

theorem support_product_pair (F G : MonoidAlgebra (Polynomial K) Γ)
    (γ : Γ) (hγ : γ ∈ (F * G).coeff.support) :
    ∃ a ∈ F.coeff.support, ∃ b ∈ G.coeff.support, a * b = γ := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp hγ
  rw [MonoidAlgebra.coeff_mul]
  refine sum_eq_zero fun a ha => sum_eq_zero fun b hb => ?_
  exact ite_eq_right (fun he => h ⟨a, ha, b, hb, he⟩)

theorem support_log_mul (f : Γ → ℝ) (hf : ∀ a b, f (a * b) = f a + f b)
    (F G : MonoidAlgebra (Polynomial K) Γ) (A B : ℝ)
    (hF : ∀ a ∈ F.coeff.support, f a ≤ A)
    (hG : ∀ b ∈ G.coeff.support, f b ≤ B) :
    ∀ γ ∈ (F * G).coeff.support, f γ ≤ A + B := by
  intro γ hγ
  obtain ⟨a, ha, b, hb, rfl⟩ := support_product_pair F G γ hγ
  rw [hf]
  exact add_le_add (hF a ha) (hG b hb)

theorem support_log_one (f : Γ → ℝ) (hf : ∀ a b, f (a * b) = f a + f b)
    (γ : Γ) (hγ : γ ∈ (1 : MonoidAlgebra (Polynomial K) Γ).coeff.support) : f γ ≤ 0 := by
  classical
  have he : γ = 1 := by
    by_contra h
    apply Finsupp.mem_support_iff.mp hγ
    change (MonoidAlgebra.single (1 : Γ) (1 : Polynomial K)).coeff γ = 0
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right (Ne.symm h)]
  have hz := hf 1 1
  rw [one_mul] at hz
  rw [he]
  linarith

theorem support_log_product {ι : Type*}
    (f : Γ → ℝ) (hf : ∀ a b, f (a * b) = f a + f b)
    (F : ι → MonoidAlgebra (Polynomial K) Γ) (A : ι → ℝ)
    (hF : ∀ i, ∀ a ∈ (F i).coeff.support, f a ≤ A i)
    (s : Finset ι) (e : ι → ℕ) :
    ∀ γ ∈ (∏ i ∈ s, (F i) ^ e i).coeff.support, f γ ≤ ∑ i ∈ s, (e i : ℝ) * A i := by
  classical
  have hp (i : ι) (d : ℕ) :
      ∀ γ ∈ (F i ^ d).coeff.support, f γ ≤ (d : ℝ) * A i := by
    induction d with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      exact support_log_one f hf
    | succ d ih =>
      rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
      exact support_log_mul f hf _ _ _ _ ih (hF i)
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact support_log_one f hf
  | @insert i s h ih =>
    rw [prod_insert h, sum_insert h]
    exact support_log_mul f hf _ _ _ _ (hp i _) ih

variable [NumberField K]

theorem support_abv_max (χ : Γ →* K) (v : Place K) (m : ℕ) {n : ℕ}
    (F : Fin n → MonoidAlgebra (Polynomial K) Γ) (e : Fin n → ℕ)
    (ι : Fin n → Type) [∀ i, Finite (ι i)] (x : ∀ i, ι i → K)
    (hF : ∀ i, ∀ a ∈ (F i).coeff.support, ∃ j, x i j = χ a ^ m)
    (γ : Γ) (hγ : γ ∈ (∏ i, F i ^ e i).coeff.support) :
    Real.log (v.abv (χ γ)) * m ≤ ∑ i, (e i : ℝ) * Real.log (v.abvMax (x i)) := by
  have hn (a : Γ) : χ a ≠ 0 := by
    intro hz
    have he := congrArg χ (mul_inv_cancel a)
    rw [map_mul, hz, zero_mul, map_one] at he
    exact zero_ne_one he
  refine support_log_product (fun a => Real.log (v.abv (χ a)) * m) ?_
    F (fun i => Real.log (v.abvMax (x i))) ?_ univ e γ hγ
  · intro a b
    rw [map_mul, map_mul, Real.log_mul (v.abv.pos (hn a)).ne' (v.abv.pos (hn b)).ne',
      add_mul]
  · intro i a ha
    obtain ⟨j, hj⟩ := hF i a ha
    have h := v.le_abvMax (Set.finite_range (x i)) j
    rw [hj] at h
    have h' := Real.log_le_log (v.abv.pos (pow_ne_zero m (hn a))) h
    rw [map_pow, Real.log_pow, mul_comm] at h'
    exact h'

theorem product_mass_comparison (v : Place K) {n : ℕ}
    (ι : Fin n → Type) (x : ∀ i, ι i → K) (z : Fin n → K) (hz : ∀ i, z i ≠ 0)
    (e : Fin n → ℕ) (A : ℝ)
    (hA : A ≤ ∑ i, (e i : ℝ) * Real.log (v.abvMax (x i))) :
    v.weight * (A - Real.log (v.abv (∏ i, z i ^ e i))) ≤
      ∑ i, (e i : ℝ) * mass (x i) (z i) v := by
  rw [map_prod, Real.log_prod (fun i _ => (v.abv.pos (pow_ne_zero _ (hz i))).ne')]
  simp only [map_pow, Real.log_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub hA le_rfl) v.weight_pos.le) ?_
  rw [← sum_sub_distrib, mul_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [← mul_sub, mass, mul_left_comm]

end Q474.Arithmetic
