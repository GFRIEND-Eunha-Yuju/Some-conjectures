import Q473.Height.Homogeneous
import Q473.Height.RationalHeight

/-!
# Presenting the height of a rational function

The two forms are fixed before choosing the point. Their coefficient bounds
therefore have a single exceptional set. The finite support used for the
product formula can depend on the point.
-/

open Filter

namespace Q473.Height

variable {P D k V : Type*} [Field k]

/-- On the prescribed domain, a function is a quotient of two forms of
the same degree. A form with no terms is the zero form. -/
def HasHomogeneousPresentation (x : P → D → k) (f : P → k) (good : P → Prop) : Prop :=
  ∃ (d n m : ℕ) (c : Fin n → k) (a : Fin n → Fin d → D)
      (b : Fin m → k) (e : Fin m → Fin d → D),
    ∀ p, good p →
      (∑ i : Fin m, b i * ∏ j : Fin d, x p (e i j)) ≠ 0 ∧
      f p = (∑ i : Fin n, c i * ∏ j : Fin d, x p (a i j)) /
        (∑ i : Fin m, b i * ∏ j : Fin d, x p (e i j))

/-- The maximum of finitely many projective coordinates has absolute value
one at almost every place, even if some coordinates vanish. -/
theorem projective_max_eventually_one [Finite D] (v : V → AbsoluteValue k ℝ)
    (x : D → k) (X : V → ℝ) (hx : ∃ j, x j ≠ 0)
    (hX : ∀ u, IsGreatest (Set.range fun j => v u (x j)) (X u))
    (hunit : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1) :
    ∀ᶠ u in cofinite, X u = 1 := by
  obtain ⟨j, hj⟩ := hx
  have hle : ∀ᶠ u in cofinite, ∀ i, v u (x i) ≤ 1 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : x i = 0
    · exact Eventually.of_forall fun u => by
        rw [hi, (v u).map_zero]
        exact zero_le_one
    · exact (hunit (x i) hi).mono fun _ hu => hu.le
  filter_upwards [hle, hunit (x j) hj] with u hu huj
  obtain ⟨i, hi⟩ := (hX u).1
  exact le_antisymm (hi.symm.le.trans (hu i))
    (huj.symm.le.trans ((hX u).2 ⟨j, rfl⟩))

/-- Construct the input for the global height estimate from a homogeneous
presentation, the product formula and the elementary place properties. -/
theorem homogeneousHeightData_of_presentation [Finite D]
    (x : P → D → k) (v : V → AbsoluteValue k ℝ) (X : P → V → ℝ) (w : V → ℝ)
    (hx : ∀ p, ∃ j, x p j ≠ 0)
    (hX : ∀ p u, IsGreatest (Set.range fun j => v u (x p j)) (X p u))
    (hv : ∀ᶠ u in cofinite, ∀ y z : k, v u (y + z) ≤ max (v u y) (v u z))
    (hunit : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (hprod : ∀ z : k, z ≠ 0 → (∑ᶠ u, w u * Real.log (v u z)) = 0)
    (f : P → k) (good : P → Prop) (h : HasHomogeneousPresentation x f good) :
    Nonempty (HomogeneousHeightData w (fun p u => Real.log (X p u))
      (fun p => ∑ᶠ u, w u * Real.log (max 1 (v u (f p)))) good) := by
  classical
  obtain ⟨d, n, m, c, a, b, e, hform⟩ := h
  have hint (z : k) : ∀ᶠ u in cofinite, v u z ≤ 1 := by
    by_cases hz : z = 0
    · exact Eventually.of_forall fun u => by
        rw [hz, (v u).map_zero]
        exact zero_le_one
    · exact (hunit z hz).mono fun _ hu => hu.le
  obtain ⟨B, C, hC, hgood, hbound⟩ :=
    homogeneous_pair_bounds v hv Finset.univ c a Finset.univ b e
      (fun i _ => hint (c i)) (fun i _ => hint (b i))
  refine ⟨⟨d, B, C, hC, hgood, ?_⟩⟩
  intro p hp
  let numerator := ∑ i : Fin n, c i * ∏ j : Fin d, x p (a i j)
  let denominator := ∑ i : Fin m, b i * ∏ j : Fin d, x p (e i j)
  have hden : denominator ≠ 0 := (hform p hp).1
  have hquot : f p = numerator / denominator := (hform p hp).2
  have hle (u : V) (i : D) : v u (x p i) ≤ X p u := (hX p u).2 ⟨i, rfl⟩
  have hpos (u : V) : 0 < X p u := by
    obtain ⟨j, hj⟩ := hx p
    exact ((v u).pos_iff.mpr hj).trans_le (hle u j)
  have hmax := projective_max_eventually_one v (x p) (X p) (hx p) (hX p) hunit
  have hs := eventually_cofinite.mp ((hunit denominator hden).and hmax)
  refine ⟨hs.toFinset, (fun u => v u numerator), (fun u => v u denominator), X p,
    (fun u => (v u).pos_iff.mpr hden), hpos, hbound (x p) (X p) hpos hle,
    ?_, hprod denominator hden, (fun _ => rfl), ?_⟩
  · intro u hu
    by_contra hbad
    exact hu (hs.mem_toFinset.mpr hbad)
  · apply congrArg (fun g : V → ℝ => ∑ᶠ u, g u)
    funext u
    rw [hquot, map_div₀]

end Q473.Height
