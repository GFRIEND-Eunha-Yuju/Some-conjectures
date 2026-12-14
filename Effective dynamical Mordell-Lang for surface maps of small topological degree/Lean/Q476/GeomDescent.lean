import Mathlib
import Q476.GeomKernelHeight

/-!
# Descent of a polynomial vector from an algebraic extension

The polynomial identities may be proved over the algebraic closure. Only
the finite collection of coefficients and the original ground field are
needed to choose a number field for the height calculation.
-/

namespace Q476.GeomDescent

open GeomKernelHeight GeomPlaces

/-- A single finite extension contains every coefficient. This applies to
a finite collection of vectors by taking the product of the index types. -/
theorem common_number_field (K : Type*) [Field K] [NumberField K]
    {L σ T : Type*} [Field L] [Algebra K L] [Algebra.IsIntegral K L] [Fintype T]
    (p : T → MvPolynomial σ L) :
    ∃ E : IntermediateField K L, NumberField E ∧
      ∃ r : T → MvPolynomial σ E,
        (∀ t, MvPolynomial.map (algebraMap E L) (r t) = p t) ∧
        ∀ t, (r t).support = (p t).support := by
  classical
  let s : Finset L := Finset.univ.biUnion fun t => (p t).coeffs
  let E := IntermediateField.adjoin K (s : Set L)
  let _ : FiniteDimensional K E := by
    unfold E
    infer_instance
  have represent (t : T) :
      ∃ r : MvPolynomial σ E, MvPolynomial.map (algebraMap E L) r = p t := by
    change p t ∈ Set.range (MvPolynomial.map (algebraMap E L))
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    intro a ha
    have hs : a ∈ s := Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, ha⟩
    have hE : a ∈ E := IntermediateField.subset_adjoin K (s : Set L) hs
    exact ⟨⟨a, hE⟩, rfl⟩
  choose r hr using represent
  refine ⟨E, NumberField.of_module_finite K E, r, hr, ?_⟩
  intro t
  rw [← hr t]
  exact (MvPolynomial.support_map_of_injective (r t) (algebraMap E L).injective).symm

variable {E L J : Type*} [Field E] [Field L]

/-- All multidegrees survive descent along a field embedding. -/
theorem degrees_of_map {I : Type*} {D : I → Type*}
    [∀ i, Fintype (D i)] [Fintype J] (φ : E →+* L)
    {r : MvPolynomial (Sigma D ⊕ J) E} {p : MvPolynomial (Sigma D ⊕ J) L}
    (hmap : MvPolynomial.map φ r = p) {m : ℕ} {c : I → ℕ}
    (hp : GeomLocal.HasDegrees p m c) : GeomLocal.HasDegrees r m c := by
  intro d hd
  apply hp d
  rw [← hmap, MvPolynomial.support_map_of_injective r φ.injective]
  exact hd

/-- Field embeddings commute with evaluation of each coordinate of a triple. -/
theorem map_vector (φ : E →+* L)
    {r : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) E}
    {p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) L}
    (hmap : ∀ j, MvPolynomial.map φ (r j) = p j)
    (x : Fin 2 → J → E) (y : J → E) (j : J) :
    φ (vector r x y j) =
      vector p (fun i a => φ (x i a)) (fun a => φ (y a)) j := by
  have coords :
      φ ∘ GeomLocal.coordinates (D := fun _ : Fin 2 => J) x y =
        GeomLocal.coordinates (D := fun _ : Fin 2 => J)
          (fun i a => φ (x i a)) (fun a => φ (y a)) := by
    funext a
    cases a <;> rfl
  unfold vector
  rw [MvPolynomial.map_eval, hmap j, coords]

/-- Nonvanishing and the full family of cross equations descend at once. -/
theorem descend_at (φ : E →+* L) (y f : J → E) (F : J → L) (q : ℕ)
    (hmap : ∀ j, φ (f j) = F j) (hn : F ≠ 0)
    (hc : ∀ i j, F i * φ (y j) ^ q = F j * φ (y i) ^ q) :
    f ≠ 0 ∧ ∀ i j, f i * y j ^ q = f j * y i ^ q := by
  constructor
  · intro h
    apply hn
    funext j
    rw [← hmap j, h]
    exact map_zero φ
  · intro i j
    apply φ.injective
    rw [map_mul, map_mul, map_pow, map_pow, hmap i, hmap j]
    exact hc i j

/-- The number field and the integer bound are fixed before the triple is
chosen. The nonvanishing and cross tests use the original polynomial vector
over L. No density of number-field points is required. -/
theorem exists_descended_bound (K : Type*) [Field K] [NumberField K]
    [Algebra K L] [Algebra.IsIntegral K L] [Fintype J]
    (p : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) L)
    {m b : ℕ} (hm : 0 < m)
    (hp : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (p j) m ![b, 1]) :
    ∃ (M : IntermediateField K L) (hM : NumberField M),
      letI := hM
      ∃ (r : J → MvPolynomial (Sigma (fun _ : Fin 2 => J) ⊕ J) M) (A : ℕ),
        1 ≤ (A : ℝ) ∧ (∀ j, MvPolynomial.map (algebraMap M L) (r j) = p j) ∧
        (∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (r j) m ![b, 1]) ∧
        ∀ (x : Fin 2 → J → M) (y : J → M),
          let X := fun i a => algebraMap M L (x i a)
          let Y := fun a => algebraMap M L (y a)
          (∀ i, x i ≠ 0) → y ≠ 0 → vector p X Y ≠ 0 →
          (∀ i j, vector p X Y i * Y j ^ (m * (4 * b + 2 + 1)) =
            vector p X Y j * Y i ^ (m * (4 * b + 2 + 1))) →
          (4 * (b : ℝ) + 2) * normalizedHeight y - Real.log A / m ≤
            normalizedHeight (x 1) + b * normalizedHeight (x 0) := by
  obtain ⟨M, hM, r, hmap, _⟩ := common_number_field K p
  let _ := hM
  have hr : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => J) (r j) m ![b, 1] :=
    fun j => degrees_of_map (algebraMap M L) (hmap j) (hp j)
  obtain ⟨A, hA, bound⟩ := uniform_triple r (b := b) hm hr
  refine ⟨M, hM, r, A, hA, hmap, hr, ?_⟩
  intro x y
  dsimp only
  intro hx hy hn hc
  obtain ⟨hne, hcross⟩ := descend_at (algebraMap M L) y (vector r x y) _
    (m * (4 * b + 2 + 1)) (map_vector _ hmap x y) hn hc
  exact bound x y hx hy hne hcross

end Q476.GeomDescent
