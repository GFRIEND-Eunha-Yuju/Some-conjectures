import Mathlib

/-!
# Free variables in a standard monomial cell of a surface graph

One indeterminate records the degree in each of the three projective
factors. The coefficients belong to the function field of the surface.
The indexing type can be the subtype of free coordinates of a single cell.
-/

namespace Q476.GeomFree

open MvPolynomial

variable {K E A ι : Type*} [Field K] [Field E] [Algebra K E]
  [CommRing A] [Algebra K A]

/-- Linear independence of all monomials forces injectivity of evaluation. -/
theorem independent_of_monomials (x : ι → A)
    (h : LinearIndependent K (fun d : ι →₀ ℕ => d.prod fun i n => x i ^ n)) :
    AlgebraicIndependent K x := by
  have heval :
      Finsupp.linearCombination K (fun d : ι →₀ ℕ => d.prod fun i n => x i ^ n) =
        (aeval x : MvPolynomial ι K →ₐ[K] A).toLinearMap.comp
          (Finsupp.linearCombination K (basisMonomials ι K)) := by
    ext
    simp [aeval_monomial]
  rw [linearIndependent_iff_injective_finsuppLinearCombination, heval] at h
  rw [algebraicIndependent_iff_injective_aeval]
  intro p q hpq
  apply (basisMonomials ι K).repr.injective
  apply h
  simp only [LinearMap.comp_apply, Module.Basis.linearCombination_repr]
  exact hpq

/-- The degree markers contribute three to the transcendence degree. -/
theorem trdeg_three (hE : Algebra.trdeg K E = 2) :
    Algebra.trdeg K (MvPolynomial (Fin 3) E) = 5 := by
  rw [← trdeg_add_eq (A := MvPolynomial (Fin 3) E) K E, hE,
    MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin, Cardinal.lift_natCast]
  norm_num

theorem card_le_five [Fintype ι] (hE : Algebra.trdeg K E = 2)
    {x : ι → MvPolynomial (Fin 3) E} (h : AlgebraicIndependent K x) :
    Fintype.card ι ≤ 5 := by
  have hc := h.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, trdeg_three hE, Cardinal.lift_ofNat] at hc
  exact_mod_cast hc

/-- This applies in particular to the inclusion into the fraction field.
The independence hypothesis is tested after applying the algebra map. -/
theorem card_le_five_of_map [Fintype ι] (hE : Algebra.trdeg K E = 2)
    (x : ι → MvPolynomial (Fin 3) E) (φ : MvPolynomial (Fin 3) E →ₐ[K] A)
    (h : LinearIndependent K (fun d : ι →₀ ℕ => d.prod fun i n => φ (x i) ^ n)) :
    Fintype.card ι ≤ 5 :=
  card_le_five hE (AlgebraicIndependent.of_comp (x := x) φ
    (independent_of_monomials (φ ∘ x) h))

/-- In the polynomial ring the variables are the coordinate functions
multiplied by their respective block indeterminates. -/
theorem free_card_le_five [Fintype ι] (hE : Algebra.trdeg K E = 2)
    (block : ι → Fin 3) (f : ι → E)
    (h : LinearIndependent K (fun d : ι →₀ ℕ =>
      d.prod fun i n => (C (f i) * X (block i)) ^ n)) :
    Fintype.card ι ≤ 5 :=
  card_le_five hE (independent_of_monomials (fun i => C (f i) * X (block i)) h)

/-- Restrict an independent family of standard monomials to coordinates
whose every exponent vector, extended by zero, is standard. -/
theorem independent_of_standard {σ : Type*} (x : σ → A)
    (standard : (σ →₀ ℕ) → Prop) (e : ι ↪ σ)
    (he : ∀ d : ι →₀ ℕ, standard (d.embDomain e))
    (h : LinearIndependent K (fun d : {v : σ →₀ ℕ // standard v} =>
      d.val.prod fun i n => x i ^ n)) :
    LinearIndependent K (fun d : ι →₀ ℕ => d.prod fun i n => x (e i) ^ n) := by
  have hsub := h.comp (fun d : ι →₀ ℕ =>
      (⟨d.embDomain e, he d⟩ : {v : σ →₀ ℕ // standard v}))
    (fun _ _ h' => Finsupp.embDomain_injective e (congrArg Subtype.val h'))
  simpa only [Function.comp_def, Finsupp.prod_embDomain] using hsub

/-- A standard cell has at most five free variables, including in cases
where some of the projective blocks have no free variable. -/
theorem standard_card_le_five {σ : Type*} [Fintype ι] (hE : Algebra.trdeg K E = 2)
    (block : σ → Fin 3) (f : σ → E) (standard : (σ →₀ ℕ) → Prop) (e : ι ↪ σ)
    (he : ∀ d : ι →₀ ℕ, standard (d.embDomain e))
    (h : LinearIndependent K (fun d : {v : σ →₀ ℕ // standard v} =>
      d.val.prod fun i n => (C (f i) * X (block i)) ^ n)) :
    Fintype.card ι ≤ 5 :=
  free_card_le_five hE (block ∘ e) (f ∘ e)
    (independent_of_standard (fun i => C (f i) * X (block i)) standard e he h)

end Q476.GeomFree
