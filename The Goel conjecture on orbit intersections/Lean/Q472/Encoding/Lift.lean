import Q472.Arithmetic.Tail

/-!
Transfer the signed complex subsums in the arithmetic tail criterion to
vectors over the coefficient field. The coordinates must be given by
polynomials over that field. The map acts on each coordinate separately.
-/

namespace Q472.Encoding.Lift

open Q472.Arithmetic.Readout Q472.Pairing.Matching Q472.Spectral

variable {K ι I J : Type*} [Field K]

noncomputable def raw (a : I → Kˣ) (P : I → ι → Polynomial K) (n : ℕ)
    (i : I) : ι → K :=
  (a i : K) ^ n • (fun l => (P i l).eval (n : K))

def mapVector (σ : K →+* ℂ) : (ι → K) →+ (ι → ℂ) where
  toFun v l := σ (v l)
  map_zero' := by
    funext l
    exact map_zero σ
  map_add' v w := by
    funext l
    exact map_add σ (v l) (w l)

theorem mapVector_injective (σ : K →+* ℂ) :
    Function.Injective (mapVector (ι := ι) σ) := by
  intro v w h
  funext l
  exact σ.injective (congrFun h l)

theorem map_raw (σ : K →+* ℂ) (a : I → Kˣ) (P : I → ι → Polynomial K)
    (x : I → ℕ → ι → ℂ)
    (hx : ∀ i n l, x i n l = σ ((P i l).eval (n : K))) (n : ℕ) (i : I) :
    mapVector σ (raw a P n i) = term (roots σ a) x n i := by
  funext l
  change σ ((a i : K) ^ n * (P i l).eval (n : K)) = σ (a i : K) ^ n * x i n l
  rw [map_mul, map_pow, hx]

/-- Every finite set of occurrences has zero sum in one representation
exactly when it has zero sum in the other. -/
theorem signed_zero_iff (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ)
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (hx : ∀ i n l, x i n l = σ ((P i l).eval (n : K)))
    (hy : ∀ j m l, y j m l = σ ((Q j l).eval (m : K)))
    (n m : ℕ) (s : Finset (I ⊕ J)) :
    (∑ z ∈ s, signed (term (roots σ a) x n) (term (roots σ b) y m) z) = 0 ↔
      (∑ z ∈ s, signed (raw a P n) (raw b Q m) z) = 0 := by
  have h : signed (term (roots σ a) x n) (term (roots σ b) y m) =
      fun z => mapVector σ (signed (raw a P n) (raw b Q m) z) := by
    funext z
    cases z with
    | inl i => exact (map_raw σ a P x hx n i).symm
    | inr j =>
      change -(term (roots σ b) y m j) = mapVector σ (-(raw b Q m j))
      rw [map_neg, map_raw σ b Q y hy m j]
  rw [h]
  exact Pairing.Encoding.sum_zero_iff (mapVector σ) (mapVector_injective σ)
    (signed (raw a P n) (raw b Q m)) s

end Q472.Encoding.Lift
