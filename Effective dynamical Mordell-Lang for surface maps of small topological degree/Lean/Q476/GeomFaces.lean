import Mathlib
import Q476.GeomHilbertCells
import Q476.GeomKernelHeight

/-! Determine the leading form of the trigraded Hilbert polynomial from
six projection comparisons. Degree coordinates are in orbit order. -/

namespace Q476.GeomFaces

open GeomRankLimit GeomHilbertCells GeomKernelHilbert GeomKernelHeight

/-- The forgotten coordinates can be held fixed at arbitrarily large degrees.
The shift and the onset of the comparison may depend on the fixed degree. -/
def FaceBounds (U : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (rank : ℕ) : Prop :=
  ∀ M : ℕ, ∃ t c N : ℕ, M ≤ t ∧ ∀ n : ℕ, N ≤ n →
    rank * U n ≤ W t n ∧ W t n ≤ rank * U (n + c)

theorem FaceBounds.leading {U : ℕ → ℕ} {W : ℕ → ℕ → ℕ} {rank : ℕ}
    (bounds : FaceBounds U W rank) {u w : ℝ} (hu : HasLeading U u) (M : ℕ)
    (hw : ∀ t : ℕ, M ≤ t → HasLeading (W t) w) : w = (rank : ℝ) * u := by
  obtain ⟨t, c, N, ht, h⟩ := bounds M
  exact leading_of_rank_bounds U (W t) rank c u w hu (hw t ht) ⟨N, h⟩

/-- The three base functions count degrees on the surface and on the
two graphs. The six bounds refer to the corresponding projections. -/
structure ProjectionBounds (H : (Fin 3 → ℕ) → ℕ) (b S d₁ d₂ : ℕ) where
  base : ℕ → ℕ
  pair₁ : ℕ → ℕ
  pair₂ : ℕ → ℕ
  baseLeading : HasLeading base ((S : ℝ) / 2)
  pair₁Leading : HasLeading pair₁ ((1 + (b : ℝ)) * S / 2 + d₁)
  pair₂Leading : HasLeading pair₂ ((1 + (b : ℝ) ^ 2) * S / 2 + d₂)
  axis₀ : FaceBounds base (fun t n => H ![n, t, t]) 1
  axis₁ : FaceBounds base (fun t n => H ![t, n, t]) b
  axis₂ : FaceBounds base (fun t n => H ![t, t, n]) (b ^ 2)
  face₀₁ : FaceBounds pair₁ (fun t n => H ![n, n, t]) 1
  face₀₂ : FaceBounds pair₂ (fun t n => H ![n, t, n]) 1
  face₁₂ : FaceBounds pair₁ (fun t n => H ![t, n, n]) b

theorem graph_form {H : (Fin 3 → ℕ) → ℕ} {b S d₁ d₂ : ℕ}
    (g : ProjectionBounds H b S d₁ d₂) (Q : ℝ → ℝ → ℝ → ℝ)
    (hQ : IsQuadraticForm3 Q) (a l c d : ℝ) (N : ℕ)
    (poly : ∀ i j k : ℕ, N ≤ i → N ≤ j → N ≤ k →
      (H ![i, j, k] : ℝ) = Q i j k + a * i + l * j + c * k + d)
    (r : ℝ) :
    Q b r 1 = graphQuadratic b S d₁ d₂ r := by
  have ray := hasLeading_ray (fun i j k => H ![i, j, k]) Q hQ a l c d N poly
  have h0 : Q 1 0 0 = (S : ℝ) / 2 := by
    have h := g.axis₀.leading (w := Q 1 0 0) g.baseLeading N (by
      intro t ht
      simpa using ray 1 0 0 0 t t (Or.inl Nat.zero_lt_one) (Or.inr ht) (Or.inr ht))
    simpa using h
  have h1 : Q 0 1 0 = (b : ℝ) * ((S : ℝ) / 2) := by
    apply g.axis₁.leading g.baseLeading N
    intro t ht
    simpa using ray 0 1 0 t 0 t (Or.inr ht) (Or.inl Nat.zero_lt_one) (Or.inr ht)
  have h2 : Q 0 0 1 = (b : ℝ) ^ 2 * ((S : ℝ) / 2) := by
    have h := g.axis₂.leading (w := Q 0 0 1) g.baseLeading N (by
      intro t ht
      simpa using ray 0 0 1 t t 0 (Or.inr ht) (Or.inr ht) (Or.inl Nat.zero_lt_one))
    simpa using h
  have h01 : Q 1 1 0 = (1 + (b : ℝ)) * S / 2 + d₁ := by
    have h := g.face₀₁.leading (w := Q 1 1 0) g.pair₁Leading N (by
      intro t ht
      simpa using ray 1 1 0 0 0 t (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
        (Or.inr ht))
    simpa using h
  have h02 : Q 1 0 1 = (1 + (b : ℝ) ^ 2) * S / 2 + d₂ := by
    have h := g.face₀₂.leading (w := Q 1 0 1) g.pair₂Leading N (by
      intro t ht
      simpa using ray 1 0 1 0 t 0 (Or.inl Nat.zero_lt_one) (Or.inr ht)
        (Or.inl Nat.zero_lt_one))
    simpa using h
  have h12 : Q 0 1 1 = (b : ℝ) * Q 1 1 0 := by
    rw [h01]
    apply g.face₁₂.leading g.pair₁Leading N
    intro t ht
    simpa using ray 0 1 1 t 0 0 (Or.inr ht) (Or.inl Nat.zero_lt_one) (Or.inl Nat.zero_lt_one)
  exact graphQuadratic_of_faces Q b S d₁ d₂ r hQ h0 h1 h2 h01 h02 h12

/-- In the interior no offset is needed. -/
theorem interior_leading (H : (Fin 3 → ℕ) → ℕ) (b S d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (hH : EventuallyQuadratic H) (g : ProjectionBounds H b S d₁ d₂)
    (r : ℕ) (hr : 0 < r) :
    HasLeading (fun m => H ![m * b, m * r, m]) (graphQuadratic b S d₁ d₂ r) := by
  obtain ⟨Q, hQ, a, l, c, d, N, hN⟩ := hH
  have poly : ∀ i j k : ℕ, N ≤ i → N ≤ j → N ≤ k →
      (H ![i, j, k] : ℝ) = Q i j k + a * i + l * j + c * k + d := by
    intro i j k hi hj hk
    exact hN ![i, j, k] (by
      intro p
      fin_cases p
      · exact hi
      · exact hj
      · exact hk)
  rw [← graph_form g Q hQ a l c d N poly r]
  simpa using hasLeading_ray (fun i j k => H ![i, j, k]) Q hQ a l c d N poly
    b r 1 0 0 0 (Or.inl hb) (Or.inl hr) (Or.inl Nat.zero_lt_one)

theorem kernel_hilbert (H : (Fin 3 → ℕ) → ℕ) (b S d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (hH : EventuallyQuadratic H) (g : ProjectionBounds H b S d₁ d₂) :
    ∃ vLinear vConstant wLinear wConstant : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (H ![m * b, m, m] : ℝ) =
        graphQuadratic b S d₁ d₂ 1 * (m : ℝ) ^ 2 + vLinear * m + vConstant ∧
      (H ![m * b, m + m * (4 * b + 2 + 1), m] : ℝ) =
        graphQuadratic b S d₁ d₂ (1 + (4 * (b : ℝ) + 2 + 1)) * (m : ℝ) ^ 2 +
          wLinear * m + wConstant := by
  obtain ⟨v, v₀, Nv, hv⟩ := interior_leading H b S d₁ d₂ hb hH g 1 Nat.zero_lt_one
  obtain ⟨w, w₀, Nw, hw⟩ := interior_leading H b S d₁ d₂ hb hH g
    (1 + (4 * b + 2 + 1)) (by omega)
  refine ⟨v, v₀, w, w₀, max Nv Nw, ?_⟩
  intro m hm
  obtain ⟨hmv, hmw⟩ := max_le_iff.mp hm
  constructor
  · simpa using hv m hmv
  · have h : (H ![m * b, m * (1 + (4 * b + 2 + 1)), m] : ℝ) =
        graphQuadratic b S d₁ d₂ ((1 + (4 * b + 2 + 1) : ℕ) : ℝ) * (m : ℝ) ^ 2 +
          w * m + w₀ := hw m hmw
    rw [Nat.mul_add m 1, Nat.mul_one] at h
    push_cast at h
    exact h

/-- Transfer to the two restriction spaces used by the height certificate. -/
theorem triple_hilbert {K X J : Type*} [Field K] [Fintype J]
    (x : X → Fin 2 → J → K) (y : X → J → K)
    (H : (Fin 3 → ℕ) → ℕ) (b S d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (hH : EventuallyQuadratic H) (g : ProjectionBounds H b S d₁ d₂)
    (dimensions : ∀ m r, H ![m * b, r, m] = tripleDimension x y b m r) :
    ∃ vLinear vConstant wLinear wConstant : ℝ, ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (tripleDimension x y b m m : ℝ) =
        graphQuadratic b S d₁ d₂ 1 * (m : ℝ) ^ 2 + vLinear * m + vConstant ∧
      (tripleDimension x y b m (m + m * (4 * b + 2 + 1)) : ℝ) =
        graphQuadratic b S d₁ d₂ (1 + (4 * (b : ℝ) + 2 + 1)) * (m : ℝ) ^ 2 +
          wLinear * m + wConstant := by
  obtain ⟨v, v₀, w, w₀, N, h⟩ := kernel_hilbert H b S d₁ d₂ hb hH g
  refine ⟨v, v₀, w, w₀, N, ?_⟩
  intro m hm
  rw [← dimensions m m, ← dimensions m (m + m * (4 * b + 2 + 1))]
  exact h m hm

end Q476.GeomFaces
