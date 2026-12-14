import Mathlib
import Q476.GeomKernelCertificate
import Q476.GeomCertificate
import Q476.GeomKernelHilbert

/-!
# The triple-graph height inequality from the coordinate-ring test

The two positive blocks, in order, are the first and last points of a triple.
The distinguished block is the middle point. Dimensions are computed on
the chart. The height estimate applies throughout its closure away from
the common zero locus of the chosen vector.
-/

namespace Q476.GeomKernelHeight

open GeomPlaces GeomKernelHilbert

variable {K X Z J : Type*} [Field K] [Fintype J]

/-- The restriction space has degree mb at the first point, r at the middle
point and m at the last point. -/
noncomputable def tripleDimension (x : X → Fin 2 → J → K) (y : X → J → K)
    (b m r : ℕ) : ℕ :=
  Module.finrank K (GeomGraded.values (D := fun _ : Fin 2 => J) x y
    (fun i => m * ![b, 1] i) r)

/-- The entire polynomial vector evaluated at one triple. -/
noncomputable def vector (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K)
    (x : Fin 2 → J → K) (y : J → K) (j : J) : K :=
  MvPolynomial.eval (GeomLocal.coordinates (D := fun _ : Fin 2 => J) x y) (p j)

variable [NumberField K]

/-- One constant suffices at all triples satisfying the cross equations.
This step includes clearing denominators and bounding all coefficients. -/
theorem uniform_triple (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K)
    {m b : ℕ} (hm : 0 < m)
    (hp : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (p j) m ![b, 1]) :
    ∃ A : ℕ, 1 ≤ (A : ℝ) ∧ ∀ (x : Fin 2 → J → K) (y : J → K),
      (∀ i, x i ≠ 0) → y ≠ 0 → vector p x y ≠ 0 →
      (∀ i j, vector p x y i * y j ^ (m * (4 * b + 2 + 1)) =
        vector p x y j * y i ^ (m * (4 * b + 2 + 1))) →
      (4 * (b : ℝ) + 2) * normalizedHeight y - Real.log A / m ≤
        normalizedHeight (x 1) + b * normalizedHeight (x 0) := by
  obtain ⟨A, hA, h⟩ := GeomCertificate.uniform_height_comparison
    (D := fun _ : Fin 2 => J) (fun _ : Unit => p) hm (4 * b + 2) ![b, 1] (fun _ => hp)
  refine ⟨A, hA, ?_⟩
  intro x y hx hy hn hc
  apply sub_le_iff_le_add.mpr
  have bound := h () x y (vector p x y) hx hy hn (fun _ => rfl) hc
  simpa [Fin.sum_univ_two, add_comm] using bound

/-- From the integer test and the two Hilbert polynomials to a nonzero
multihomogeneous certificate and the height recurrence on its nonzero locus. -/
theorem exists_height_certificate [TopologicalSpace Z]
    (ι : X → Z) (x : Z → Fin 2 → J → K) (y : Z → J → K)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (hx : ∀ z ∈ closure (Set.range ι), ∀ i, x z i ≠ 0)
    (hy : ∀ z ∈ closure (Set.range ι), y z ≠ 0)
    (b S d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (search : Fintype.card J * ((4*b+2+1) * (4*b+2+1+2) * S +
      4 * (4*b+2+1) * d₁) < (2*b+1) * S + 4*d₁ + 2*d₂)
    (vLinear vConstant wLinear wConstant : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (tripleDimension (x ∘ ι) (y ∘ ι) b m m : ℝ) =
        graphQuadratic b S d₁ d₂ 1 * (m : ℝ) ^ 2 + vLinear * m + vConstant ∧
      (tripleDimension (x ∘ ι) (y ∘ ι) b m (m + m * (4*b+2+1)) : ℝ) =
        graphQuadratic b S d₁ d₂ (1 + (4 * (b : ℝ) + 2 + 1)) * (m : ℝ) ^ 2 +
          wLinear * m + wConstant)
    (closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K,
      GeomGraded.HasDegrees (D := fun _ : Fin 2 => J) r
        (fun i => m * ![b, 1] i) (m + m * (4*b+2+1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 2 => J) (x z) (y z)) r = 0}) :
    ∃ (m A : ℕ) (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K),
      0 < m ∧ 1 ≤ (A : ℝ) ∧
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (p j) m ![b, 1]) ∧
      (∃ u, vector p (x (ι u)) (y (ι u)) j₀ ≠ 0) ∧
      (∀ z ∈ closure (Set.range ι), ∀ i j,
        vector p (x z) (y z) i * y z j ^ (m * (4 * b + 2 + 1)) =
        vector p (x z) (y z) j * y z i ^ (m * (4 * b + 2 + 1))) ∧
      ∀ z ∈ closure (Set.range ι), vector p (x z) (y z) ≠ 0 →
        (4 * (b : ℝ) + 2) * normalizedHeight (y z) - Real.log A / m ≤
          normalizedHeight (x z 1) + b * normalizedHeight (x z 0) := by
  obtain ⟨N, gap⟩ := kernel_gap_of_integer_test
    (fun m => tripleDimension (x ∘ ι) (y ∘ ι) b m m)
    (fun m => tripleDimension (x ∘ ι) (y ∘ ι) b m (m + m * (4*b+2+1)))
    b S (Fintype.card J) d₁ d₂ hb search vLinear vConstant wLinear wConstant hilbert
  let m := N + 1
  have hm : 0 < m := Nat.succ_pos N
  obtain ⟨p, hp, hn, hc⟩ := GeomKernelCertificate.exists_certificate_on_closure
    (D := fun _ : Fin 2 => J) ι x y ![b, 1] m (m * (4*b+2+1)) j₀ pivot
    (gap m (Nat.le_succ N)) (closed m)
  obtain ⟨A, hA, bound⟩ := uniform_triple p (b := b) hm hp
  exact ⟨m, A, p, hm, hA, hp, hn, hc, fun z hz h =>
    bound (x z) (y z) (hx z hz) (hy z hz) h (hc z hz)⟩

end Q476.GeomKernelHeight
