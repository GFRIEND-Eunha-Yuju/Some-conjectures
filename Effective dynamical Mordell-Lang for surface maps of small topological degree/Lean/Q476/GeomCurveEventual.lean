import Mathlib
import Q476.GeomCurveKernel
import Q476.GeomCurveSeparation

/-! A common large degree may be used on all integral curve components. -/
namespace Q476.GeomCurveEventual

open GeomCurveKernel GeomGraded

variable {K X Z J : Type*} [Field K] [Fintype J] [TopologicalSpace Z]

/-- Restricting homogeneous functions to a dense chart preserves dimension. -/
theorem chart_dimension (ι : X → Z) (x : Z → Fin 1 → J → K) (y : Z → J → K)
    (dense : DenseRange ι) (B m : ℕ)
    (closed : ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      HasDegrees (D := fun _ : Fin 1 => J) r (fun i => m * ![B] i) m →
        IsClosed {z | MvPolynomial.eval (GeomLocal.coordinates
          (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0}) :
    pairDimension x y B m m = pairDimension (x ∘ ι) (y ∘ ι) B m m := by
  let U := values (D := fun _ : Fin 1 => J) x y (fun i => m * ![B] i) m
  let W := values (D := fun _ : Fin 1 => J) (x ∘ ι) (y ∘ ι) (fun i => m * ![B] i) m
  have mem (f : U) : f.val ∘ ι ∈ W := by
    obtain ⟨p, hp, he⟩ := mem_values_iff.mp f.property
    exact mem_values_iff.mpr ⟨p, hp, fun u => he (ι u)⟩
  let restrict : U →ₗ[K] W :=
    { toFun := fun f => ⟨f.val ∘ ι, mem f⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective restrict := by
    intro f g eq
    obtain ⟨p, hp, he⟩ := mem_values_iff.mp (U.sub_mem f.property g.property)
    have center : IsClosed {z | (f.val - g.val) z = 0} := by
      simpa only [he] using closed p hp
    have subset : Set.range ι ⊆ {z | (f.val - g.val) z = 0} := by
      rintro _ ⟨u, rfl⟩
      exact sub_eq_zero.mpr (congrArg (fun h : W => h.val u) eq)
    apply Subtype.ext
    exact sub_eq_zero.mp (funext fun z => closure_minimal subset center (dense z))
  have surj : Function.Surjective restrict := by
    intro g
    obtain ⟨p, hp, he⟩ := mem_values_iff.mp g.property
    let f : Z → K := fun z => MvPolynomial.eval (GeomLocal.coordinates
      (D := fun _ : Fin 1 => J) (x z) (y z)) p
    have hf : f ∈ U := mem_values_iff.mpr ⟨p, hp, fun _ => rfl⟩
    exact ⟨⟨f, hf⟩, Subtype.ext (funext he)⟩
  exact (LinearEquiv.ofBijective restrict ⟨inj, surj⟩).finrank_eq

variable (ι : X → Z) (x : Z → Fin 1 → J → K) (y : Z → J → K)
    (j₀ : J) (pivot : ∀ u, y (ι u) j₀ ≠ 0)
    (B e D₀ D₁ : ℕ)
    (gap : (Fintype.card J - 1) * (e + 1) * D₁ < B * D₀ + D₁)
    (c d : ℝ)
    (hilbert : ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (pairDimension (x ∘ ι) (y ∘ ι) B m m : ℝ) = ((B : ℝ) * D₀ + D₁) * m + c ∧
      (pairDimension (x ∘ ι) (y ∘ ι) B m (m + m * (e + 1)) : ℝ) =
        ((B : ℝ) * D₀ + ((e : ℝ) + 2) * D₁) * m + d)
    (closed : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      HasDegrees (D := fun _ : Fin 1 => J) r
        (fun i => m * ![B] i) (m + m * (e + 1)) →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0})

include ι x y j₀ pivot B e D₀ D₁ gap c d hilbert closed

theorem eventually_pair_certificate :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → 0 < m ∧
      ∃ p : J → MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) (p j) m ![B]) ∧
        (∃ u, vector p (x (ι u)) (y (ι u)) j₀ ≠ 0) ∧
        ∀ z ∈ closure (Set.range ι), ∀ i j,
          vector p (x z) (y z) i * y z j ^ (m * (e + 1)) =
          vector p (x z) (y z) j * y z i ^ (m * (e + 1)) := by
  obtain ⟨N, bound⟩ := eventually_curve_gap
    (fun m => pairDimension (x ∘ ι) (y ∘ ι) B m m)
    (fun m => pairDimension (x ∘ ι) (y ∘ ι) B m (m + m * (e + 1)))
    (Fintype.card J - 1) B e D₀ D₁ gap c d hilbert
  refine ⟨N + 1, fun m hm => ⟨by omega, ?_⟩⟩
  exact GeomSharpCertificate.exists_certificate_on_closure
    (D := fun _ : Fin 1 => J) ι x y ![B] m (m * (e + 1)) j₀ pivot
    (bound m (by omega)) (closed m)

theorem eventual_data (dense : DenseRange ι) (positive : 0 < B)
    (hx : ∀ z, x z 0 ≠ 0) (hy : ∀ z, y z ≠ 0)
    (distinct : ∀ z w : Z, w ≠ z →
      (∃ i j, x z 0 i * x w 0 j ≠ x z 0 j * x w 0 i) ∨
      (∃ i j, y z i * y w j ≠ y z j * y w i))
    (irreducible : IsPreirreducible (Set.univ : Set Z))
    (closedBase : ∀ m : ℕ, ∀ r : MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
      HasDegrees (D := fun _ : Fin 1 => J) r (fun i => m * ![B] i) m →
        IsClosed {z | MvPolynomial.eval
          (GeomLocal.coordinates (D := fun _ : Fin 1 => J) (x z) (y z)) r = 0}) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : J → MvPolynomial (Sigma (fun _ : Fin 1 => J) ⊕ J) K,
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 1 => J) (p j) m ![B]) ∧
        (∀ z i j, vector p (x z) (y z) i * y z j ^ (m * (e + 1)) =
          vector p (x z) (y z) j * y z i ^ (m * (e + 1))) ∧
        {z | vector p (x z) (y z) = 0}.Finite := by
  obtain ⟨N, cert⟩ := eventually_pair_certificate ι x y j₀ pivot B e D₀ D₁ gap c d hilbert closed
  have weights (m : ℕ) : (fun i : Fin 1 => m * ![B] i) = (fun _ => m * B) := by
    funext i
    fin_cases i
    rfl
  have full : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (GeomCurveSeparation.space x y (n * B) n) : ℝ) =
        ((B * D₀ + D₁ : ℕ) : ℝ) * n + c := by
    obtain ⟨M, hM⟩ := hilbert
    refine ⟨M, ?_⟩
    intro n hn
    have h := (hM n hn).1
    rw [← chart_dimension ι x y dense B n (closedBase n)] at h
    unfold pairDimension at h
    rw [weights n] at h
    rw [Nat.cast_add, Nat.cast_mul]
    exact h
  refine ⟨N, ?_⟩
  intro m hm
  obtain ⟨_, p, hp, ⟨u, hu⟩, hc⟩ := cert m hm
  refine ⟨p, hp, fun z => hc z (dense z), ?_⟩
  have hp₀ := hasDegrees_scaled_iff.mpr (hp j₀)
  rw [weights m] at hp₀
  have finite := GeomCurveSeparation.finite_polynomial_zeros x y hx hy distinct
    positive irreducible (fun n q hq => closedBase n q (by rw [weights n]; exact hq))
    c full (p j₀) hp₀ ⟨ι u, hu⟩
  exact finite.subset (fun z hz => congrFun hz j₀)

end Q476.GeomCurveEventual
