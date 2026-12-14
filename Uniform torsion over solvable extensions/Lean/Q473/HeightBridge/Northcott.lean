import Q473.Height.RationalHeight
import Q473.HeightBridge.Peaks

/-! From scalar Northcott finiteness to projective Northcott finiteness. -/

open Filter

namespace Q473.Height

variable {P D k V : Type*} [Field k] [Fintype D] [Nonempty D]

/-- Every coordinate ratio has scalar height at most the projective height.
The degree-one homogeneous estimate has no coefficient error. -/
theorem coordinate_ratio_height_le (v : V → AbsoluteValue k ℝ) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u)
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (hprod : ∀ z : k, z ≠ 0 → (∑ᶠ u, w u * Real.log (v u z)) = 0)
    (x : D → k) (hx : x ≠ 0) (i j : D) (hi : x i ≠ 0) :
    (∑ᶠ u, w u * Real.log (max 1 (v u (x j / x i)))) ≤
      ∑ᶠ u, w u * Real.log (peak (v u) x) := by
  classical
  have hs := eventually_cofinite.mp ((hu (x i) hi).and (eventually_peak_eq_one v hu hx))
  have hbound (u : V) :
      max (v u (x j)) (v u (x i)) ≤ 1 * peak (v u) x ^ 1 := by
    rw [one_mul, pow_one]
    exact max_le (le_peak (v u) x j) (le_peak (v u) x i)
  have hsupport (u : V) (h : u ∉ hs.toFinset) : v u (x i) = 1 ∧ peak (v u) x = 1 := by
    by_contra hbad
    exact h (hs.mem_toFinset.mpr hbad)
  have h := rational_height_le hs.toFinset ∅ w (fun u => v u (x j))
    (fun u => v u (x i)) (fun u => peak (v u) x) (fun _ => 1) 1 hw
    (fun _ => le_rfl) (fun _ _ => rfl) (fun u => (v u).pos_iff.mpr hi)
    (fun u => peak_pos (v u) hx) hbound hsupport (hprod (x i) hi)
  simpa only [map_div₀, Nat.cast_one, one_mul, Finset.sum_empty, add_zero] using h

/-- Choose a nonzero denominator separately at each point. The normalized
vectors distinguish the points and take their entries in a fixed finite set. -/
theorem projective_northcott (v : V → AbsoluteValue k ℝ) (w : V → ℝ)
    (x : P → D → k) (hx : ∀ p, x p ≠ 0)
    (inj : ∀ p q (c : k), c ≠ 0 → (∀ i, x p i = c * x q i) → p = q)
    (hw : ∀ u, 0 ≤ w u)
    (hu : ∀ z : k, z ≠ 0 → ∀ᶠ u in cofinite, v u z = 1)
    (hprod : ∀ z : k, z ≠ 0 → (∑ᶠ u, w u * Real.log (v u z)) = 0)
    (scalar : ∀ r : ℝ, {z : k | (∑ᶠ u, w u * Real.log (max 1 (v u z))) ≤ r}.Finite) :
    ∀ r : ℝ, {p | (∑ᶠ u, w u * Real.log (peak (v u) (x p))) ≤ r}.Finite := by
  classical
  intro r
  choose i hi using (fun p => Function.ne_iff.mp (hx p))
  have hden (p : P) : x p (i p) ≠ 0 := hi p
  let values := {z : k | (∑ᶠ u, w u * Real.log (max 1 (v u z))) ≤ r}
  letI : Fintype values := (scalar r).fintype
  refine Set.Finite.of_injOn (f := fun p j => x p j / x p (i p))
    (t := Set.range (fun a : D → values => fun j => (a j : k))) ?_ ?_
    (Set.finite_range _)
  · intro p hp
    exact ⟨fun j => ⟨x p j / x p (i p),
      (coordinate_ratio_height_le v w hw hu hprod (x p) (hx p) (i p) j (hden p)).trans hp⟩,
      rfl⟩
  · intro p _ q _ heq
    refine inj p q (x p (i p) / x q (i q)) (div_ne_zero (hden p) (hden q)) ?_
    intro j
    have he : x p j / x p (i p) = x q j / x q (i q) := congrFun heq j
    calc
      x p j = x q j / x q (i q) * x p (i p) := (div_eq_iff (hden p)).mp he
      _ = x p (i p) / x q (i q) * x q j := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (x q j)]

end Q473.Height
