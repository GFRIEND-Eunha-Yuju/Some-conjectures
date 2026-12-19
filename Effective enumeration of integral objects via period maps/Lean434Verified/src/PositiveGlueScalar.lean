import PositiveGluePolynomial

open MvPolynomial
namespace Positive
variable {k F σ : Type} [Field k] [Field F] [Algebra k F] {r : ℕ}

theorem glue_scalar (u : σ → F) (B : Fin r → MvPolynomial σ k)
    (v : Fin r → F) {c : F} (hc : c ≠ 0) (h : ∀ j, aeval u (B j) = c * v j)
    (m : ℕ) (a : Fin r → MvPolynomial σ k) (x : σ → F) :
    (∑ j, aeval x (a j) * aeval u (B j) ^ m) =
      c ^ m * ∑ j, aeval x (a j) * v j ^ m := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h, mul_pow, mul_left_comm]

theorem glue_scalar_iff (u : σ → F) (B : Fin r → MvPolynomial σ k)
    (v : Fin r → F) {c : F} (hc : c ≠ 0) (h : ∀ j, aeval u (B j) = c * v j)
    (t : σ → F) (l : σ) (hl : t l ≠ 0) (hu : ∀ i, u i = t i / t l)
    (m d : ℕ) (a : Fin r → MvPolynomial σ k) (b : σ → Fin r → MvPolynomial σ k) :
    (∃ w : F, w ≠ 0 ∧ w = ∑ j, aeval u (a j) * aeval u (B j) ^ m ∧
      ∀ i, u i ≠ 0 → (∑ j, aeval (fun z => u z / u i) (b i j) * aeval u (B j) ^ m) =
        u i ^ d * w) ↔
    (∃ s : F, s ≠ 0 ∧ s * t l ^ d = ∑ j, aeval u (a j) * v j ^ m ∧
      ∀ i, t i ≠ 0 → s * t i ^ d =
        ∑ j, aeval (fun z => t z / t i) (b i j) * v j ^ m) := by
  have eq (i : σ) : (fun z => u z / u i) = (fun z => t z / t i) := by
    funext z
    rw [hu z,hu i,div_div_div_cancel_right₀ hl]
  have he (s : F) (i : σ) :
      u i ^ d * (c ^ m * (s * t l ^ d)) = c ^ m * (s * t i ^ d) := by
    rw [hu, div_pow]
    have hn := pow_ne_zero d hl
    field_simp
  constructor
  · rintro ⟨w,hw,ha,hb⟩
    let s := w / (c ^ m * t l ^ d)
    have hn := mul_ne_zero (pow_ne_zero m hc) (pow_ne_zero d hl)
    have hw' : w = c ^ m * (s * t l ^ d) := by
      unfold s
      rw [mul_left_comm, div_mul_cancel₀ _ hn]
    refine ⟨s,div_ne_zero hw hn,?_,?_⟩
    · rw [hw', glue_scalar u B v hc h] at ha
      exact mul_left_cancel₀ (pow_ne_zero m hc) ha
    intro i hi
    have hi' := hb i (by rw [hu]; exact div_ne_zero hi hl)
    rw [hw',he,eq,glue_scalar u B v hc h] at hi'
    exact mul_left_cancel₀ (pow_ne_zero m hc) hi'.symm
  · rintro ⟨s,hs,ha,hb⟩
    refine ⟨c ^ m * (s * t l ^ d),mul_ne_zero (pow_ne_zero m hc)
      (mul_ne_zero hs (pow_ne_zero d hl)),?_,?_⟩
    · rw [ha,glue_scalar u B v hc h]
    intro i hi
    have hn : t i ≠ 0 := fun hz => hi (by rw [hu,hz,zero_div])
    rw [eq,glue_scalar u B v hc h,he,hb i hn]

#print axioms glue_scalar_iff
end Positive
