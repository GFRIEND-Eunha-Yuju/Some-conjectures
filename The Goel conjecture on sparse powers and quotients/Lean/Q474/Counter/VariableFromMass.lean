import Q474.Counter.GaloisSquarefree
import Q474.Counter.RootEvaluation
import Q474.Counter.OrbitCount

namespace Q474.Counter
open Polynomial
open scoped BigOperators

variable {K R Γ ι κ : Type*} [Field K] [CharZero K] [Algebra ℚ K]
  [FiniteDimensional ℚ K] [Normal ℚ K] [CommGroup Γ] [Fintype ι] [Fintype κ]
  [CommRing R] [IsDedekindDomain R] [Algebra R K] [IsFractionRing R K]

def firstCovered {w : ℕ} (start b c : Fin w → ℕ) (r : Fin w) : ℕ :=
  max (start r) (Q474.cutoff (b r) (c r) + 1)

set_option synthInstance.maxSize 1500 in
theorem variable_from_mass {f : ℚ[X]} (hf : Irreducible f) (b : ι → Kˣ)
    (hb : ∀ i, (f.map (algebraMap ℚ K)).IsRoot (b i : K))
    (hall : ∀ x : K, (f.map (algebraMap ℚ K)).IsRoot x → ∃ i, (b i : K) = x)
    (hnt : ∀ i j, i ≠ j → ¬ IsOfFinOrder (b i / b j)) {w : ℕ} (hw : 0 < w)
    (χ : Γ →* Kˣ) (hinj : Function.Injective χ) (g : ι → Γ)
    (hg : ∀ i, χ (g i) = b i ^ w) (hgen : Subgroup.closure (Set.range g) = ⊤)
    (coord : κ → Additive Γ →+ ℤ) (sep : ∀ x y, x ≠ y → ∃ i, coord i x ≠ coord i y)
    (hcard : 1 < Fintype.card ι) (c : ι → K) (hc : ∀ i, c i ≠ 0)
    (u : ℕ → ℤ) (hu : ∀ n, (u n : K) = ∑ i, c i * (b i : K) ^ n)
    (count start B C : Fin w → ℕ)
    (a : Fin w → AddMonoidAlgebra K (Additive Γ)) (ha : ∀ r, IsUnit (a r))
    (p : ∀ r, Fin (count r) → AddMonoidAlgebra K (Additive Γ))
    (e : ∀ r, Fin (count r) → ℕ)
    (hprod : ∀ r : Fin w, rootForm g (fun i => c i * (b i : K) ^ r.val) =
      a r * ∏ j, p r j ^ e r j)
    (hnz : ∀ r m, start r ≤ m → ∀ j, rootEval χ m (p r j) ≠ 0)
    (data : ∀ r m, start r ≤ m →
      OrbitMass R (rootEval χ m (a r)) (fun j => rootEval χ m (p r j)))
    (bounds : ∀ r m h, MeetsOrbitBounds (data r m h) m (B r) (C r)) :
    (∀ n, variableCutoff (firstCovered start B C) ≤ n → HasSimplePrime (u n)) ∧
    (∀ n, n ∈ powerIndices u (variableCutoff (firstCovered start B C)) ↔
      IsPerfectPower (u n)) := by
  classical
  letI : UniqueSums (Additive Γ) := uniqueSums_of_separating_weights coord sep
  letI : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  have hi := rootFamily_index_injective b hnt hw χ g hg
  have hclass : ∀ r : Fin w, ∀ m, firstCovered start B C r ≤ m →
      HasSimplePrime (u (w * m + r.val)) := by
    intro r m hm
    obtain ⟨hstart, hcut⟩ := max_le_iff.mp hm
    have hcoeff (i : ι) : c i * (b i : K) ^ r.val ≠ 0 :=
      mul_ne_zero (hc i) (pow_ne_zero _ (b i).ne_zero)
    obtain ⟨action, htrans⟩ :=
      galois_transitive_support hf b hb hall hnt hw χ hinj g hg hgen hcoeff
    letI := action
    have hsize := rootForm_card hi hcoeff
    have heval := (rootEval_rootForm χ g b c w r.val hg m).trans (hu _).symm
    exact hasSimplePrime_of_orbit_count (K ≃ₐ[ℚ] K) coord _ (fun x _ y _ => sep x y)
      htrans (hsize.symm ▸ hcard) (ha r) (p r) (e r) (hprod r) (rootEval χ m) heval
      (hnz r m hstart) (data r m hstart) ((bounds r m hstart).gap hcut)
  exact ⟨hasSimplePrime_after_cutoff u hw _ hclass, variable_indices_exact u hw _ hclass⟩

end Q474.Counter
