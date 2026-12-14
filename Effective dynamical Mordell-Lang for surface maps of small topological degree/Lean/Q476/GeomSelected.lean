import Mathlib
import Q476.AlgoDegreeTest
import Q476.GeomChartDynamics

/-! The step used in the orbit algorithm and the triple graph use the
same integer test. The input degree sequence is read from the diagonal
Hilbert coefficients of the two-factor graphs. -/

namespace Q476.GeomSelected

open GeomSurfaceCertificate GeomKernelHeight GeomProjection GeomRankLimit
open scoped Pointwise

variable {L E X Z J : Type*} [Field L] [Field E] [Algebra L E] [Fintype J]

/-- The projective degree of a graph with respect to the product embedding
is (1 + δⁿ) S + 2 dₙ. -/
def DegreeData (s : Algo.DegreeInput) (A : Submodule L E) (φ : E →ₐ[L] E) : Prop :=
  Module.finrank φ.fieldRange E = s.δ ∧
  HasLeading (fun n : ℕ => Module.finrank L ↥(A ^ n)) ((s.Hsq : ℝ) / 2) ∧
  ∀ k : ℕ, 0 < k →
    HasLeading (fun n : ℕ => Module.finrank L ↥((A * A.map (φ ^ k).toLinearMap) ^ n))
      ((1 + ((s.δ ^ k : ℕ) : ℝ)) * s.Hsq / 2 + s.d k)

theorem double_pullback (A : Submodule L E) (φ : E →ₐ[L] E) (k : ℕ) :
    A.map (φ ^ (2*k)).toLinearMap =
      (A.map (φ ^ k).toLinearMap).map (φ ^ k).toLinearMap := by
  rw [two_mul, pow_add]
  apply SetLike.ext
  intro z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(φ ^ k) x, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

theorem geometric_certificate_at_step [TopologicalSpace X] [Nonempty X] [TopologicalSpace Z]
    (s : Algo.DegreeInput) (hJ : s.J = Fintype.card J)
    (ι : X → Z) (x : Z → Fin 2 → J → L) (y : Z → J → L)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (order : MonomialOrder (Sigma (fun _ : Fin 2 => J) ⊕ J))
    (irreducible : IsPreirreducible (Set.univ : Set X))
    (closed : ∀ p : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) L,
      IsClosed {u : X | MvPolynomial.eval
        (fun i => coordinates (x ∘ ι) (y ∘ ι) i u) p = 0})
    (surface : Algebra.trdeg L (GeomChartField.B (coordinates (x ∘ ι) (y ∘ ι))) = 2)
    (R : Subalgebra L (X → L)) (a : (Sigma (fun _ : Fin 2 => J) ⊕ J) → R)
    (ha : ∀ i, (a i : X → L) = coordinates (x ∘ ι) (y ∘ ι) i)
    (η : R →ₐ[L] E) (hη : Function.Injective η)
    (φ : E →ₐ[L] E) (f : J → E)
    (h0 : ∀ j, η (a (Sum.inl ⟨0,j⟩)) = f j)
    (h1 : ∀ j, η (a (Sum.inr j)) = (φ ^ s.step.val) (f j))
    (h2 : ∀ j, η (a (Sum.inl ⟨1,j⟩)) = (φ ^ s.step.val) ((φ ^ s.step.val) (f j)))
    (A : Submodule L E) (hA : A = Submodule.span L (Set.range f))
    (one : (1 : E) ∈ A) (generates : functionField A = ⊤)
    (degrees : DegreeData s A φ)
    (b : ℕ) (associated : b = s.δ ^ s.step.val)
    (projective_closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) L,
      GeomGraded.HasDegrees (D := fun _ : Fin 2 => J) r
        (fun i => m * ![b, 1] i) (m + m * (4*b+2+1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 2 => J) (x z) (y z)) r = 0}) :
    ∃ (m : ℕ) (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) L),
      0 < m ∧
      (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (p j) m ![b, 1]) ∧
      (∃ u, vector p (x (ι u)) (y (ι u)) j₀ ≠ 0) ∧
      ∀ z ∈ closure (Set.range ι), ∀ i j,
        vector p (x z) (y z) i * y z j ^ (m * (4 * b + 2 + 1)) =
        vector p (x z) (y z) j * y z i ^ (m * (4 * b + 2 + 1)) := by
  subst b
  obtain ⟨rank, base, graphs⟩ := degrees
  have hk := s.step.property.1
  have first := graphs s.step.val hk
  have second := graphs (2 * s.step.val) (Nat.mul_pos (by decide) hk)
  have dbl : ((s.δ ^ (2 * s.step.val) : ℕ) : ℝ) = ((s.δ ^ s.step.val : ℕ) : ℝ) ^ 2 := by
    rw [two_mul, pow_add, Nat.cast_mul, pow_two]
  rw [double_pullback, dbl] at second
  have hb : 1 ≤ s.δ ^ s.step.val := one_le_pow₀ s.hδ
  have projections := GeomChartDynamics.chart_projections (x ∘ ι) (y ∘ ι) R a ha η hη
    (φ ^ s.step.val) f h0 h1 h2 A hA one generates (s.δ ^ s.step.val) s.Hsq
    (s.d s.step.val) (s.d (2 * s.step.val)) hb
    (GeomIterateRank.finrank_pow φ rank s.step.val) base first second
  refine geometric_certificate ι x y j₀ pivot order irreducible closed surface
    (s.δ ^ s.step.val) s.Hsq (s.d s.step.val) (s.d (2*s.step.val)) hb
    ?_ projections projective_closed
  rw [← hJ]
  exact s.step.property.2

end Q476.GeomSelected
