import Q473.Polar.Count
import Q473.Polar.Image
import Q473.Polar.Index
import Q473.Polar.Gap
import Q473.Polar.Primes

namespace Q473.Polar

structure PolarPrime (P : ℕ) where
  p : ℕ
  prime : p.Prime
  mod_four : p % 4 = 1
  bound : p ≤ P
  a : ℤ
  c : ℤ
  root : (p : ℤ) ^ 2 ∣ a ^ 2 + 1
  cross : (p : ℤ) ^ 2 ∣ 2 * a * c + 1

theorem choose_marks (C : ℕ) :
    ∃ (P : ℕ) (s : Fin (C + 1) → PolarPrime P),
      1 ≤ P ∧ Function.Injective (fun j => (s j).p) := by
  obtain ⟨p, P, hinj, hp, hfour, hbound, _⟩ := exists_polar_primes C
  choose a c ha hc using fun i => exists_polar_coefficients (hp i) (hfour i)
  exact ⟨P, fun i => ⟨p i, hp i, hfour i, hbound i, a i, c i, ha i, hc i⟩,
    (hp 0).pos.trans_le (hbound 0), hinj⟩

/-- Coordinates on O² and E². One column of the shear has primitive
image in the quotient. -/
structure IntersectionCoordinates (i : ℕ) where
  n : ℕ
  j : (Fin (2 * i) → ℤ) →+ (Fin n → ℤ)
  Z : (Fin (2 * i) → ℤ) →+ (Fin n → ℤ)
  π : (Fin n → ℤ) →+ (Fin (2 * i) → ℤ)
  retract : ∀ y, π (j y) = y
  φ : (Fin n → ℤ) →+ ℤ
  vanish : ∀ y, φ (j y) = 0
  x₀ : Fin (2 * i) → ℤ
  primitive : φ (Z x₀) = -1

variable {i P : ℕ}

theorem IntersectionCoordinates.index_lower (D : IntersectionCoordinates i)
    {p : ℕ} (hp : Nat.Prime p) :
    p ^ (4 * i + 2) ≤ (intersectionLattice p D.j D.Z).index := by
  letI : NeZero p := ⟨hp.ne_zero⟩
  rw [intersectionLattice_index p D.j D.Z (coordinateReduction p (Fin D.n))
    (coordinateReduction_kernel p (Fin D.n))]
  exact intersection_image_card_lower (p := p) (i := i) (AddEquiv.refl _) D.j D.Z
    (coordinateReduction p (Fin D.n)) (coordinateReduction_kernel p (Fin D.n))
    (intersectionMap D.j D.Z (coordinateReduction p (Fin D.n)))
    (intersectionMap_apply _ _ _) D.π D.retract D.φ D.vanish D.x₀ D.primitive

variable {V Y : Type*} [NormedAddCommGroup V] [Module ℚ V]

/-- The geometric data for one potential gap. A coincident pair gives
an isometry. The volume comparison uses that the isometry restricts to
the short subspace, an assertion established separately from the gap. -/
structure MarkedIntersections (Y : Type*) (L : AddSubgroup V) (i P : ℕ) (r : ℝ) where
  coordinates : IntersectionCoordinates i
  point : PolarPrime P → Y
  volume : PolarPrime P → ℝ
  base : ℝ
  positive : 0 < base
  scaled : ∀ s : PolarPrime P, ((intersectionLattice s.p coordinates.j coordinates.Z).index : ℝ) * base =
    (s.p : ℝ) ^ (4 * i) * volume s
  compare : ∀ s t, point s = point t →
    ∃ G : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
      (∀ x, ∑ j, ‖G x j‖ ^ 2 = ∑ j, ‖x j‖ ^ 2) ∧
      (∀ x : Fin 4 → V, (∀ a, x a ∈ L) → ∀ j, (s.p * t.p) • G x j ∈ L) ∧
      ((Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r)).map G.toLinearMap =
        Submodule.pi Set.univ (fun _ : Fin 4 => shortSpan L r) → volume s = volume t)

variable [FiniteDimensional ℚ V] {L : AddSubgroup V} {C : ℕ}

theorem no_marked_gap [Finite Y] (hcard : Nat.card Y ≤ C)
    (s : Fin (C + 1) → PolarPrime P) (hP : 1 ≤ P)
    (hinj : Function.Injective (fun j => (s j).p))
    {r t U : ℝ} (hrank : MinimaRanks L i r t)
    (M : MarkedIntersections Y L i P r) :
    ¬ (P : ℝ) ^ 2 * max r U < t := by
  intro gap
  apply no_excess_marked_points (i := i) hcard (fun j => (s j).p)
    (fun j => (intersectionLattice (s j).p M.coordinates.j M.coordinates.Z).index)
    (fun j => (s j).prime) hinj
    (fun j => intersectionLattice_index_free (s j).prime M.coordinates.j M.coordinates.Z)
    (fun j => M.coordinates.index_lower (s j).prime) (fun j => M.point (s j))
  intro j k heq
  obtain ⟨G, hiso, hclear, hvol⟩ := M.compare (s j) (s k) heq
  have hbound : (↑((s j).p * (s k).p) : ℝ) ≤ (P : ℝ) ^ 2 := by
    rw [pow_two]
    exact_mod_cast Nat.mul_le_mul (s j).bound (s k).bound
  have hsame := hvol (hrank.map_shortSpan_power_eq G hiso
    (Nat.mul_pos (s j).prime.pos (s k).prime.pos) hclear
    (one_le_pow₀ (by exact_mod_cast hP : (1 : ℝ) ≤ P)) hbound gap)
  have hv := M.scaled (s k)
  rw [← hsame] at hv
  exact scaled_indices_of_volume M.positive (M.scaled (s j)) hv

/-- The bound P is selected from the point bound C alone. The geometric
construction is required only when a strict gap occurs. -/
theorem uniform_minimum_of_marked_intersections [Finite Y]
    (hcard : Nat.card Y ≤ C) (μ : ℕ → ℝ) {rank cap : ℕ}
    (hrank : 0 < rank) (hcap : rank ≤ cap) {U : ℝ}
    (hU : 0 ≤ U) (first : μ 1 ≤ U)
    (minima : ∀ k : ℕ, 1 ≤ k → k < rank → μ k < μ (k + 1) →
      MinimaRanks L k (μ k) (μ (k + 1)))
    (s : Fin (C + 1) → PolarPrime P) (hP : 1 ≤ P)
    (hinj : Function.Injective (fun j => (s j).p))
    (construct : ∀ k : ℕ, 1 ≤ k → k < rank →
      (P : ℝ) ^ 2 * max (μ k) U < μ (k + 1) →
      Nonempty (MarkedIntersections Y L k P (μ k))) :
    μ rank ≤ ((P : ℝ) ^ 2) ^ (cap - 1) * U := by
  apply uniform_last_minimum_le μ hrank hcap (by exact_mod_cast hP) hU first
  intro k hk hlt gap
  obtain ⟨M⟩ := construct k hk hlt gap
  have hstrict : μ k < μ (k + 1) := by
    have hreal : 1 ≤ (P : ℝ) := by exact_mod_cast hP
    exact ((le_max_left (μ k) U).trans (le_mul_of_one_le_left
      (hU.trans (le_max_right _ _)) (one_le_pow₀ hreal))).trans_lt gap
  exact no_marked_gap hcard s hP hinj (minima k hk hlt hstrict) M gap

end Q473.Polar
