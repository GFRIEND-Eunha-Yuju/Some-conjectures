import Q474.Counter.GaloisSupport
import Q474.Counter.OrbitSquarefree
import Mathlib.FieldTheory.Galois.Basic

namespace Q474.Counter

open Polynomial

variable {K Γ ι κ : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [Normal ℚ K] [CommGroup Γ] [Fintype ι] [Fintype κ]

/-- Squarefreeness on the entire Galois orbit over the coefficient field.
The coordinates need only separate points of the generated exponent group. -/
theorem rootForm_squarefree {f : ℚ[X]} (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) {w : ℕ} (hw : 0 < w)
    (χ : Γ →* Kˣ) (hinj : Function.Injective χ) (g : ι → Γ)
    (hg : ∀ i, χ (g i) = b i ^ w) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (coord : κ → Additive Γ →+ ℤ) (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (hcard : 1 < Fintype.card ι) {c : ι → K} (hc : ∀ i, c i ≠ 0) :
    Squarefree (rootForm g c) := by
  classical
  letI : UniqueSums (Additive Γ) := uniqueSums_of_separating_weights coord sep
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  obtain ⟨action, htrans⟩ :=
    galois_transitive_support hf b hb hall hnt hw χ hinj g hg hgen hc
  letI := action
  have hi := rootFamily_index_injective b hnt hw χ g hg
  have hne : rootForm g c ≠ 0 := by
    intro hz
    have h := rootForm_card hi hc
    rw [hz, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty] at h
    omega
  exact orbit_squarefree (K ≃ₐ[ℚ] K) coord sep (rootForm g c) hne htrans

end Q474.Counter
