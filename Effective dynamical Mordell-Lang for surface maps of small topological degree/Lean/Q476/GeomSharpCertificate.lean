import Mathlib
import Q476.GeomKernelSharp
import Q476.GeomKernelCertificate

/-!
# Q476. Cross equations with one redundant quotient condition removed

The lift at the distinguished coordinate is automatic. Only the other
coordinates contribute to the dimension bound.
-/

namespace Q476.GeomSharpCertificate

open GeomGraded

variable {K X J : Type*} [Field K]

theorem exists_cross [Fintype J]
    (V W : Submodule K (X → K)) [FiniteDimensional K V] [FiniteDimensional K W]
    (y : X → J → K) (q : ℕ) (j₀ : J) (hy : ∀ x, y x j₀ ≠ 0)
    (mul_mem : ∀ (j : J) {v : X → K}, v ∈ V → (fun x => v x * y x j ^ q) ∈ W)
    (hdim : (Fintype.card J - 1) * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V) :
    ∃ F : J → V, (∃ x, (F j₀).val x ≠ 0) ∧
      ∀ x i j, (F i).val x * y x j ^ q = (F j).val x * y x i ^ q := by
  have hinj : Function.Injective (GeomCoordinate.mulCoordinate V W y q mul_mem j₀) := by
    intro v w heq
    apply Subtype.ext
    funext x
    exact mul_right_cancel₀ (pow_ne_zero q (hy x))
      (congrArg (fun u : W => u.val x) heq)
  obtain ⟨v, hv, F, hF, hmul⟩ := GeomKernelSharp.exists_simultaneous_lift_at
    (GeomCoordinate.mulCoordinate V W y q mul_mem j₀) (GeomCoordinate.mulCoordinate V W y q mul_mem)
    hinj hdim j₀ rfl
  have hcoord (i : J) (x : X) :
      (F i).val x * y x j₀ ^ q = v.val x * y x i ^ q :=
    congrArg (fun u : W => u.val x) (hmul i)
  refine ⟨F, ?_, ?_⟩
  · rw [hF]
    by_contra! hall
    exact hv (Subtype.ext (funext hall))
  · intro x i j
    apply mul_right_cancel₀ (pow_ne_zero q (hy x))
    rw [mul_right_comm ((F i).val x), mul_right_comm ((F j).val x),
        hcoord i x, hcoord j x, mul_right_comm]

variable {I : Type*} {D : I → Type*}
  [∀ i, Fintype (D i)] [Fintype J]

/-- A strict dimension inequality in degrees m and m+q suffices to produce
the polynomial vector. In the height application q is m times (e+1). -/
theorem exists_certificate [Fintype I] (x : X → ∀ i, D i → K) (y : X → J → K)
    (c : I → ℕ) (m q : ℕ) (j₀ : J) (hy : ∀ z, y z j₀ ≠ 0)
    (hdim : (Fintype.card J - 1) *
      (Module.finrank K (values x y (fun i => m * c i) (m + q)) -
       Module.finrank K (values x y (fun i => m * c i) m)) <
       Module.finrank K (values x y (fun i => m * c i) m)) :
    ∃ p : J → MvPolynomial (Sigma D ⊕ J) K,
      (∀ j, GeomLocal.HasDegrees (p j) m c) ∧
      (∃ z, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j₀) ≠ 0) ∧
      ∀ z i j, MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p i) * y z j ^ q =
        MvPolynomial.eval (GeomLocal.coordinates (x z) (y z)) (p j) * y z i ^ q := by
  obtain ⟨F, ⟨z, hz⟩, hcross⟩ := exists_cross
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

/-- On a graph closure, only closedness of the homogeneous zero sets in
degree m+q is required. The pivot has to be nonzero only on the chart. -/
theorem exists_certificate_on_closure [Fintype I] {Z : Type*} [TopologicalSpace Z]
    (ι : X → Z) (x : Z → ∀ i, D i → K) (y : Z → J → K)
    (c : I → ℕ) (m q : ℕ) (j₀ : J) (hy : ∀ u, y (ι u) j₀ ≠ 0)
    (hdim : (Fintype.card J - 1) *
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
    closed _ (GeomKernelCertificate.cross_degrees (hp i) (hp j) i j q)

end Q476.GeomSharpCertificate

