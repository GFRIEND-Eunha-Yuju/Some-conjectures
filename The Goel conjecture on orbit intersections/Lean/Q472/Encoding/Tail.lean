import Q472.Encoding.Family

/-!
The candidate polynomial families and their common exceptional square
are fixed before the two indices. Only the witness of the encoding
equivalences in the proof depends on the indices.
-/

namespace Q472.Encoding.Tail

open Q472.Spectral Q472.Arithmetic.Readout Q472.Height.Blocks

variable {K I J ι : Type*} [Field K] [NumberField K] [Fintype I] [Fintype J]
    [Fintype ι] [DecidableEq ι]

noncomputable def bound (coords : List ι) (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (p q : I → J → Polynomial K) (P : I → ι → Polynomial K)
    (Q : J → ι → Polynomial K) (H : ℝ) : ℕ :=
  Enumerate.scanBound (Fintype.card I + Fintype.card J) coords
    (fun w => Arithmetic.Tail.bound σ a b i j p q (Family.polynomials P Q w) H)

/-- An executable maximum of certified natural upper bounds suffices. -/
theorem bound_le_scan (coords : List ι) (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (p q : I → J → Polynomial K) (P : I → ι → Polynomial K)
    (Q : J → ι → Polynomial K) (H : ℝ) (estimate : (ι → ℕ) → ℕ)
    (h : ∀ w ∈ Enumerate.weights (Fintype.card I + Fintype.card J) coords,
      Arithmetic.Tail.bound σ a b i j p q (Family.polynomials P Q w) H ≤ estimate w) :
    bound coords σ a b i j p q P Q H ≤
      Enumerate.scanBound (Fintype.card I + Fintype.card J) coords estimate :=
  Enumerate.scanBound_mono _ coords _ estimate h

/-- Matching directly from two families of vector polynomials over the
number field and their complex realizations. No encoding data are inputs. -/
theorem matching (coords : List ι) (hcoords : ∀ i, i ∈ coords) (σ : K →+* ℂ)
    (a : I → Kˣ) (b : J → Kˣ) (i : I) (j : J)
    (ha : ¬ IsOfFinOrder (a i)) (hb : ¬ IsOfFinOrder (b j))
    (hl : ∀ u v : I, u ≠ v → ¬ IsOfFinOrder (a u / a v))
    (hr : ∀ u v : J, u ≠ v → ¬ IsOfFinOrder (b u / b v))
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (L : I → (ι → ℂ) →ₗ[ℂ] ℂ) (M : J → (ι → ℂ) →ₗ[ℂ] ℂ)
    (hx : ∀ u k, L u (x u k) = 1) (hy : ∀ v k, M v (y v k) = 1)
    (hx' : ∀ u v, v ≠ u → ∀ k, L u (x v k) = 0)
    (hy' : ∀ u v, v ≠ u → ∀ k, M u (y v k) = 0)
    (p q : I → J → Polynomial K)
    (hp : ∀ u v (k : ℕ), L u (y v k) = σ ((p u v).eval (k : K)))
    (hq : ∀ u v (k : ℕ), M v (x u k) = σ ((q u v).eval (k : K)))
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (hP : ∀ u n l, x u n l = σ ((P u l).eval (n : K)))
    (hQ : ∀ v m l, y v m l = σ ((Q v l).eval (m : K)))
    {n m : ℕ} {H : ℝ} (hH : 0 ≤ H)
    (hblock : ∀ (t : I ⊕ J → Kˣ) s, IsMinimal t s →
      blockHeight t s ≤ H * (1 + (Arithmetic.FinitePlaces.standard K).count t s))
    (hgt : bound coords σ a b i j p q P Q H < max n m) :
    (∑ u, term (roots σ a) x n u) = (∑ v, term (roots σ b) y m v) ↔
      ∃ e : I ≃ J, ∀ u, roots σ a u ^ n = roots σ b (e u) ^ m * L u (y (e u) 0) ∧
        L u (y (e u) 0) • x u n = y (e u) m := by
  obtain ⟨w, hw, c, hc, henc⟩ := Family.encode coords hcoords σ a b P Q x y hP hQ n m
    (term_ne_zero (roots_ne_zero σ a) L hx n) (term_ne_zero (roots_ne_zero σ b) M hy m)
  have hle := Enumerate.le_scanBound (Fintype.card I + Fintype.card J) coords
    (fun v => Arithmetic.Tail.bound σ a b i j p q (Family.polynomials P Q v) H) w hw
  exact Arithmetic.Tail.matching σ a b i j ha hb hl hr x y L M hx hy hx' hy' p q hp hq
    (Family.polynomials P Q w) c hc henc hH hblock (hle.trans_lt hgt)

end Q472.Encoding.Tail
