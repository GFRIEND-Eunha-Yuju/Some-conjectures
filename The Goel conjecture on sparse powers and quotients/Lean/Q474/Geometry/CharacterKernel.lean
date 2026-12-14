import Q474.Geometry.SupportDifferences
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Data.Fintype.Pi

/-! Finite kernels of weight-difference equations in a split torus. -/

namespace Q474.Geometry

open Additive

variable {K κ ι : Type*} [Field K] [Fintype κ]

/-- A torus point as a homomorphism on its character lattice. -/
noncomputable def pointOnWeights (z : κ → Kˣ) : (κ → ℤ) →ₗ[ℤ] Additive Kˣ :=
  AddMonoidHom.toIntLinearMap
    { toFun := fun u => ofMul (∏ j, z j ^ u j)
      map_zero' := by simp
      map_add' := by
        intro u v
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, ofMul_mul] }

theorem pointOnWeights_coordinate [DecidableEq κ] (z : κ → Kˣ) (i : κ) :
    pointOnWeights z (fun j => if j = i then 1 else 0) = ofMul (z i) := by
  change ofMul (∏ j, z j ^ (if j = i then (1 : ℤ) else 0)) = ofMul (z i)
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

/-- A witness for the saturation at a specific weight is a simultaneous
order bound at that weight for every point satisfying the relations. -/
theorem pointOnWeights_order (L : Submodule ℤ (κ → ℤ)) (u : κ → ℤ)
    {n : ℤ} (hn : n • u ∈ L) (z : κ → Kˣ)
    (hz : L ≤ LinearMap.ker (pointOnWeights z)) :
    (pointOnWeights z u).toMul ^ n.natAbs = 1 := by
  have he : pointOnWeights z (n • u) = 0 := LinearMap.mem_ker.mp (hz hn)
  rw [map_smul] at he
  have hp := congrArg Additive.toMul he
  rw [toMul_zsmul, toMul_zero] at hp
  rcases Int.natAbs_eq n with h | h
  · rw [h, zpow_natCast] at hp
    exact hp
  · rw [h, zpow_neg, zpow_natCast, inv_eq_one] at hp
    exact hp

/-- Coordinatewise equations obtained by clearing the denominators of the
standard basis vectors in the difference lattice. -/
theorem characterKernel_orders (L : Submodule ℤ (κ → ℤ))
    (hfull : characterSaturation L = ⊤) :
    ∃ d : κ → ℕ, (∀ i, 0 < d i) ∧ ∀ z : κ → Kˣ,
      L ≤ LinearMap.ker (pointOnWeights z) → ∀ i, z i ^ d i = 1 := by
  classical
  have h (i : κ) : ∃ n : ℤ, n ≠ 0 ∧
      n • (fun j : κ => if j = i then (1 : ℤ) else 0) ∈ L := by
    rw [← mem_characterSaturation, hfull]
    exact Submodule.mem_top
  choose n hn hmem using h
  refine ⟨fun i => (n i).natAbs, fun i => Int.natAbs_pos.mpr (hn i), ?_⟩
  intro z hz i
  have hp := pointOnWeights_order L _ (hmem i) z hz
  rw [pointOnWeights_coordinate] at hp
  exact hp

theorem finite_characterKernel (L : Submodule ℤ (κ → ℤ))
    (hfull : characterSaturation L = ⊤) :
    {z : κ → Kˣ | L ≤ LinearMap.ker (pointOnWeights z)}.Finite := by
  obtain ⟨d, hd, hpow⟩ := characterKernel_orders (K := K) L hfull
  have hf (i : κ) : (↑(rootsOfUnity (d i) K) : Set Kˣ).Finite := by
    let : NeZero (d i) := ⟨(hd i).ne'⟩
    exact Set.finite_coe_iff.mp (inferInstance : Finite (rootsOfUnity (d i) K))
  apply (Set.Finite.pi' hf).subset
  intro z hz i
  exact (mem_rootsOfUnity _ _).mpr (hpow z hz i)

/-- Finiteness needs only the support equations in the quotient lattice. -/
theorem finite_of_support_relations (S : ι → Finset (κ → ℤ))
    (hfull : characterSaturation (supportDifferenceLattice S) = ⊤)
    (Z : Set (κ → Kˣ))
    (hZ : ∀ z ∈ Z, ∀ i, ∀ x ∈ S i, ∀ y ∈ S i,
      pointOnWeights z x = pointOnWeights z y) : Z.Finite := by
  apply (finite_characterKernel (K := K) _ hfull).subset
  intro z hz
  exact (supportDifferenceLattice_le_ker_iff S _).2 (hZ z hz)

end Q474.Geometry
