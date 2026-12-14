import Mathlib
import Q476.GeomGraded
import Q476.GeomFiniteDim
import Q476.GeomCoordinate

/-!
# Multihomogeneous polynomial certificates from a dimension gap

The spaces are images of polynomial evaluation. Every coordinate of a
simultaneous lift therefore has a representative of the required degrees.
The argument works on arbitrary point sets and uses no restriction theorem
for sections of a line bundle.
-/

namespace Q476.GeomKernelCertificate

open GeomGraded

variable {K X I J : Type*} [Field K] {D : I → Type*}
  [∀ i, Fintype (D i)] [Fintype J]

/-- A strict dimension inequality in degrees m and m+q suffices to produce
the polynomial vector. In the height application q is m times (e+1). -/
theorem exists_certificate [Fintype I] (x : X → ∀ i, D i → K) (y : X → J → K)
    (c : I → ℕ) (m q : ℕ) (j₀ : J) (hy : ∀ z, y z j₀ ≠ 0)
    (hdim : Fintype.card J *
      (Module.finrank K (values x y (fun i => m * c i) (m + q)) -
       Module.finrank K (values x y (fun i => m * c i) m)) <
       Module.finrank K (values x y (fun i => m * c i) m)) :
    ∃ p : J → MvPolynomial (Sigma D ⊕ J) K,
      (∀ j, GeomLocal.HasDegrees (p j) m c) ∧
      (∃ z, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j₀) ≠ 0) ∧
      ∀ z i j, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p i) * y z j ^ q =
        MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j) * y z i ^ q := by
  obtain ⟨F, ⟨z, hz⟩, hcross⟩ := GeomCoordinate.exists_cross
    (values x y (fun i => m * c i) m) (values x y (fun i => m * c i) (m + q))
    y q j₀ hy (mul_y_pow_mem x y (fun i => m * c i) m q) hdim
  choose p hp heval using fun j =>
    (mem_values_scaled_iff (x := x) (y := y) (m := m) (c := c)).mp (F j).property
  refine ⟨p, hp, ⟨z, ?_⟩, ?_⟩
  · rw [heval j₀ z]
    exact hz
  · intro u i j
    rw [heval i u, heval j u]
    exact hcross u i j

/-- Both products have the same multidegree, and so does their difference. -/
theorem cross_degrees {p r : MvPolynomial (Sigma D ⊕ J) K} {c : I → ℕ} {m : ℕ}
    (hp : GeomLocal.HasDegrees p m c) (hr : GeomLocal.HasDegrees r m c)
    (i j : J) (q : ℕ) :
    HasDegrees (p * MvPolynomial.X (Sum.inr j) ^ q -
      r * MvPolynomial.X (Sum.inr i) ^ q) (fun a => m * c a) (m + q) := by
  apply mem_polynomials_iff.mp
  apply Submodule.sub_mem
  · apply mem_polynomials_iff.mpr
    simpa only [add_zero] using (hasDegrees_scaled_iff.mpr hp).mul
      (y_pow_degrees (K := K) (D := D) j q)
  · apply mem_polynomials_iff.mpr
    simpa only [add_zero] using (hasDegrees_scaled_iff.mpr hr).mul
      (y_pow_degrees (K := K) (D := D) i q)

/-- On a graph closure, only closedness of the homogeneous zero sets in
degree m+q is required. The pivot has to be nonzero only on the chart. -/
theorem exists_certificate_on_closure [Fintype I] {Z : Type*} [TopologicalSpace Z]
    (ι : X → Z) (x : Z → ∀ i, D i → K) (y : Z → J → K)
    (c : I → ℕ) (m q : ℕ) (j₀ : J) (hy : ∀ u, y (ι u) j₀ ≠ 0)
    (hdim : Fintype.card J *
      (Module.finrank K (values (x ∘ ι) (y ∘ ι) (fun i => m * c i) (m + q)) -
       Module.finrank K (values (x ∘ ι) (y ∘ ι) (fun i => m * c i) m)) <
       Module.finrank K (values (x ∘ ι) (y ∘ ι) (fun i => m * c i) m))
    (closed : ∀ r : MvPolynomial (Sigma D ⊕ J) K,
      HasDegrees r (fun a => m * c a) (m + q) →
        IsClosed {z | MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) r = 0}) :
    ∃ p : J → MvPolynomial (Sigma D ⊕ J) K,
      (∀ j, GeomLocal.HasDegrees (p j) m c) ∧
      (∃ u, MvPolynomial.eval (GeomLocal.coordinates (x (ι u)) (y (ι u))) (p j₀) ≠ 0) ∧
      ∀ z ∈ closure (Set.range ι), ∀ i j,
        MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p i) * y z j ^ q =
        MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j) * y z i ^ q := by
  obtain ⟨p, hp, hn, hcross⟩ := exists_certificate (x ∘ ι) (y ∘ ι) c m q j₀ hy hdim
  refine ⟨p, hp, hn, GeomCoordinate.cross_on_closure ι y q
    (fun j z => MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j)) ?_ hcross⟩
  intro i j
  simpa [GeomLocal.coordinates, sub_eq_zero] using
    closed _ (cross_degrees (hp i) (hp j) i j q)

end Q476.GeomKernelCertificate
