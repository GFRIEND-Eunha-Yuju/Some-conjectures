import Q474.Counter.RootOrbit
import Q474.Arithmetic.Independence

/-! Galois descent for the coefficients in the power sum of an integer sequence. -/

namespace Q474.Counter

open Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Algebra ℚ K] [Fintype ι]

/-- An automorphism that permutes the roots permutes their coefficients by
the same permutation. The integer values are fixed by every automorphism. -/
theorem rootFamily_coeff_equivariant (b : ι → Kˣ)
    (hinj : Function.Injective (fun i => (b i : K))) (c : ι → K) (u : ℕ → ℤ)
    (hexp : ∀ n : ℕ, (u n : K) = ∑ i, c i * (b i : K) ^ n)
    (σ : K ≃ₐ[ℚ] K) (e : ι ≃ ι) (he : ∀ i, σ (b i : K) = (b (e i) : K))
    (i : ι) : σ (c i) = c (e i) := by
  have hz (n : ℕ) (_ : 0 ≤ n) :
      ∑ j : ι, (C (σ (c j) - c (e j))).eval (n : K) * (b (e j) : K) ^ n = 0 := by
    have hσu := congrArg σ (hexp n)
    simp only [map_intCast, map_sum, map_mul, map_pow, he] at hσu
    simp only [eval_C, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (hσu.symm.trans ((hexp n).trans
      (Equiv.sum_comp e (fun j => c j * (b j : K) ^ n)).symm))
  have h := Q474.Arithmetic.independent_polynomial_exponential Finset.univ
    (fun j => (b (e j) : K)) (hinj.comp e.injective) (fun j => (b (e j)).ne_zero)
    (fun j => C (σ (c j) - c (e j))) 0 hz
  exact sub_eq_zero.mp (C_eq_zero.mp (h i (Finset.mem_univ _)))

/-- For a nonzero sequence supported on the roots of an irreducible polynomial,
vanishing of any coefficient would imply vanishing of all its conjugates. -/
theorem rootFamily_coeff_ne_zero [Normal ℚ K] {f : ℚ[X]} (hf : Irreducible f)
    (b : ι → Kˣ) (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j))
    (c : ι → K) (u : ℕ → ℤ) (hu : ∃ n, u n ≠ 0)
    (hexp : ∀ n : ℕ, (u n : K) = ∑ i, c i * (b i : K) ^ n) :
    ∀ i, c i ≠ 0 := by
  have hinj : Function.Injective (fun i => (b i : K)) := by
    intro i j hij
    have he : b i = b j := Units.ext hij
    exact rootFamily_pow_injective b hnt (w := 1) Nat.one_pos
      (congrArg (fun z : Kˣ => z ^ (1 : ℕ)) he)
  intro i hi
  have hz (j : ι) : c j = 0 := by
    obtain ⟨σ, hσ⟩ := rootFamily_transitive hf b hb i j
    let p : ι → ι := fun k => Classical.choose (rootFamily_stable hf b hb hall σ k)
    have hp (k : ι) : σ (b k : K) = (b (p k) : K) :=
      Classical.choose_spec (rootFamily_stable hf b hb hall σ k)
    have hpi : Function.Injective p := by
      intro k l hkl
      apply hinj
      apply σ.injective
      rw [hp, hp, hkl]
    let e := Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩
    have hei : e i = j := hinj ((hp i).symm.trans hσ)
    have hc := rootFamily_coeff_equivariant b hinj c u hexp σ e hp i
    rw [hei, hi, map_zero] at hc
    exact hc.symm
  obtain ⟨n, hn⟩ := hu
  apply hn
  apply (show Function.Injective (fun z : ℤ => (z : K)) from Int.cast_injective)
  change (u n : K) = ((0 : ℤ) : K)
  rw [hexp, Int.cast_zero]
  exact Finset.sum_eq_zero fun j _ => by rw [hz j, zero_mul]

end Q474.Counter
