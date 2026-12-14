import Mathlib
import Q476.GeomGraphHilbert
import Q476.GeomChartField
import Q476.GeomFaces

/-! The actual coordinate algebra of a chart supplies the Hilbert
polynomial. The numerical data for the projections then fix its
leading terms and give a certificate over the geometric base field. -/

namespace Q476.GeomSurfaceCertificate

open GeomKernelHeight GeomGraphHilbert GeomChartField GeomFaces

variable {K X Z J : Type*} [Field K] [Fintype J]

/-- The coordinates of a chart are arranged in orbit order by the
grading map. The middle block is the target of all cross equations. -/
def coordinates (x : X → Fin 2 → J → K) (y : X → J → K) :
    (Sigma (fun _ : Fin 2 => J) ⊕ J) → X → K :=
  fun i u => GeomLocal.coordinates (D := fun _ : Fin 2 => J) (x u) (y u) i

noncomputable def dimensions (x : X → Fin 2 → J → K) (y : X → J → K) :
    (Fin 3 → ℕ) → ℕ :=
  hilbert (D := fun _ : Fin 2 => J) x y

theorem dimensions_triple (x : X → Fin 2 → J → K) (y : X → J → K) (b m r : ℕ) :
    dimensions x y ![m*b,r,m] = tripleDimension x y b m r := by
  have hd : (![m*b,m] : Fin 2 → ℕ) = (fun i => m * ![b,1] i) := by
    funext i
    fin_cases i <;> simp
  change Module.finrank K (GeomGraded.values (D := fun _ : Fin 2 => J)
    x y ![m*b,m] r) = _
  rw [hd]
  rfl

/-- A nonempty irreducible affine chart with coordinate ring of
transcendence degree two has a trigraded Hilbert polynomial of degree
at most two. -/
theorem surface_hilbert [TopologicalSpace X] [Nonempty X]
    (x : X → Fin 2 → J → K) (y : X → J → K)
    (order : MonomialOrder (Sigma (fun _ : Fin 2 => J) ⊕ J))
    (irreducible : IsPreirreducible (Set.univ : Set X))
    (closed : ∀ p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K,
      IsClosed {u : X | MvPolynomial.eval (fun i => coordinates x y i u) p = 0})
    (surface : Algebra.trdeg K (B (coordinates x y)) = 2) :
    GeomHilbertCells.EventuallyQuadratic (dimensions x y) := by
  have hdom : IsDomain (B (coordinates x y)) :=
    domain (coordinates x y) irreducible closed
  exact eventually_quadratic (D := fun _ : Fin 2 => J) x y order
    (B (coordinates x y)) (coord (coordinates x y)) (fun _ => rfl)
    (η (coordinates x y)) (η_injective (coordinates x y))
    (trdeg_eq_two (coordinates x y) surface)

/-- This version has no number field assumption. Consequently the
certificate may be obtained on the geometric chart before descent. -/
theorem geometric_certificate [TopologicalSpace X] [Nonempty X] [TopologicalSpace Z]
    (ι : X → Z) (x : Z → Fin 2 → J → K) (y : Z → J → K)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (order : MonomialOrder (Sigma (fun _ : Fin 2 => J) ⊕ J))
    (irreducible : IsPreirreducible (Set.univ : Set X))
    (closed : ∀ p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K,
      IsClosed {u : X | MvPolynomial.eval
        (fun i => coordinates (x ∘ ι) (y ∘ ι) i u) p = 0})
    (surface : Algebra.trdeg K (B (coordinates (x ∘ ι) (y ∘ ι))) = 2)
    (b S d₁ d₂ : ℕ) (hb : 1 ≤ b)
    (search : Fintype.card J * ((4*b+2+1) * (4*b+2+1+2) * S +
      4 * (4*b+2+1) * d₁) < (2*b+1) * S + 4*d₁ + 2*d₂)
    (projections : ProjectionBounds (dimensions (x ∘ ι) (y ∘ ι)) b S d₁ d₂)
    (projective_closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K,
      GeomGraded.HasDegrees (D := fun _ : Fin 2 => J) r
        (fun i => m * ![b, 1] i) (m + m * (4*b+2+1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 2 => J) (x z) (y z)) r = 0}) :
    ∃ (m : ℕ) (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) K),
      0 < m ∧
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (p j) m ![b, 1]) ∧
      (∃ u, vector p (x (ι u)) (y (ι u)) j₀ ≠ 0) ∧
      ∀ z ∈ closure (Set.range ι), ∀ i j,
        vector p (x z) (y z) i * y z j ^ (m * (4 * b + 2 + 1)) =
        vector p (x z) (y z) j * y z i ^ (m * (4 * b + 2 + 1)) := by
  have poly := surface_hilbert (x ∘ ι) (y ∘ ι) order irreducible closed surface
  obtain ⟨a, c, d, e, h⟩ := triple_hilbert (x ∘ ι) (y ∘ ι)
    (dimensions (x ∘ ι) (y ∘ ι)) b S d₁ d₂ hb poly projections
    (dimensions_triple (x ∘ ι) (y ∘ ι) b)
  obtain ⟨N, gap⟩ := GeomKernelHilbert.kernel_gap_of_integer_test
    (fun m => tripleDimension (x ∘ ι) (y ∘ ι) b m m)
    (fun m => tripleDimension (x ∘ ι) (y ∘ ι) b m (m + m * (4*b+2+1)))
    b S (Fintype.card J) d₁ d₂ hb search a c d e h
  obtain ⟨p, hp, hn, hc⟩ := GeomKernelCertificate.exists_certificate_on_closure
    (D := fun _ : Fin 2 => J) ι x y ![b, 1] (N+1) ((N+1) * (4*b+2+1)) j₀ pivot
    (gap (N+1) (Nat.le_succ N)) (projective_closed (N+1))
  exact ⟨N+1, p, Nat.succ_pos N, hp, hn, hc⟩

end Q476.GeomSurfaceCertificate
