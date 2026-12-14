import Q474.Arithmetic.Quotient
import Q474.Arithmetic.Tail

/-! From the two original lists of terms to the quotient test on a residue class. -/
namespace Q474.Arithmetic
open Polynomial
variable {K Γ ι κ τ E : Type*} [Field K] [CommGroup Γ] [Field E]

noncomputable def mergedClass (s : Finset ι) (P : ι → Polynomial K)
    (b : ι → Kˣ) (g : ι → Γ) (w r : ℕ) : MonoidAlgebra (Polynomial K) Γ :=
  ∑ i ∈ s, MonoidAlgebra.single (g i)
    (C ((b i : K) ^ r) * (P i).comp (C (w : K) * X + C (r : K)))

noncomputable def polynomialSequence (s : Finset ι) (P : ι → Polynomial K)
    (b : ι → Kˣ) (n : ℕ) : K :=
  ∑ i ∈ s, (P i).eval (n : K) * (b i : K) ^ n

theorem eval_mergedClass (s : Finset ι) (P : ι → Polynomial K)
    (b : ι → Kˣ) (g : ι → Γ) (w r : ℕ) (χ : Γ →* K)
    (h : ∀ i ∈ s, χ (g i) = (b i : K) ^ w) (m : ℕ) :
    recurrenceEval χ m (mergedClass s P b g w r) = polynomialSequence s P b (w * m + r) := by
  unfold mergedClass polynomialSequence recurrenceEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [orbitEval_single, h i hi, polynomial_exponential_progression]
  rfl

theorem merged_zero_class (s : Finset ι) (P : ι → Polynomial K)
    (b : ι → Kˣ) (g : ι → Γ) (w r : ℕ) (χ : Γ →* K)
    (h : ∀ i ∈ s, χ (g i) = (b i : K) ^ w)
    (hz : mergedClass s P b g w r = 0) (m : ℕ) :
    polynomialSequence s P b (w * m + r) = 0 := by
  rw [← eval_mergedClass s P b g w r χ h m, hz, map_zero]

theorem polynomial_quotient_dichotomy [Fintype τ]
    (s : Finset ι) (P : ι → Polynomial K) (b : ι → Kˣ) (x : ι → Γ)
    (t : Finset κ) (Q : κ → Polynomial K) (d : κ → Kˣ) (y : κ → Γ)
    (w r : ℕ) (χ : Γ →* K)
    (hx : ∀ i ∈ s, χ (x i) = (b i : K) ^ w)
    (hy : ∀ i ∈ t, χ (y i) = (d i : K) ^ w)
    (σ : K →+* E) (outside : FiniteOrder E → Prop) (integral : K → Prop)
    (hord : ∀ z : K, z ≠ 0 → integral z → ∀ v : FiniteOrder E, outside v → 0 ≤ v.ord (σ z))
    (a u : MonoidAlgebra (Polynomial K) Γ)
    (c : Polynomial K) (p : τ → MonoidAlgebra (Polynomial K) Γ)
    (f g : τ → ℕ) (hu : IsUnit u)
    (hF : mergedClass s P b x w r = a * ∏ j, p j ^ f j)
    (hG : mergedClass t Q d y w r =
      MonoidAlgebra.single (1 : Γ) c * (u * ∏ j, p j ^ g j))
    (M : ℕ) (his : ∀ m ≥ M, QuotientIsolated outside (σ.comp (recurrenceEval χ m))
      a (MonoidAlgebra.single (1 : Γ) c * u) p) :
    (∃ H : MonoidAlgebra (Polynomial K) Γ, ∀ m : ℕ,
      c.eval (m : K) * polynomialSequence s P b (w * m + r) =
        polynomialSequence t Q d (w * m + r) * recurrenceEval χ m H) ∨
    (∀ m, polynomialSequence t Q d (w * m + r) ≠ 0 →
      integral (polynomialSequence s P b (w * m + r) / polynomialSequence t Q d (w * m + r)) →
        m < M) := by
  have h := recurrence_quotient_progression χ σ outside integral hord
    _ _ a u c p f g hu hF hG M his
  simpa only [eval_mergedClass s P b x w r χ hx,
    eval_mergedClass t Q d y w r χ hy] using h

end Q474.Arithmetic
