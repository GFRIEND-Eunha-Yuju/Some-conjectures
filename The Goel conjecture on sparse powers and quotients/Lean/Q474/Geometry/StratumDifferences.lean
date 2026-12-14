import Q474.Geometry.FiniteDifferences
import Q474.Geometry.TorusStratum
import Mathlib.RingTheory.FiniteType

/-! The ideal used to compute the lattice on a torus stratum is the kernel
of the ring map to its own function field, over the original base field. -/

open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

namespace Q474.Geometry

variable {K α ι : Type} [Field K] [Fintype α] {W : Scheme.{0}} [IsIntegral W]

theorem stratum_equations_iff (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (p : AddMonoidAlgebra K (α → ℤ)) :
    let ρ := i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))
    letI := ρ.spFn.toAlgebra
    p.coeff ∈ genericEquations K (fun j => W.atGen (stratumUnits i j).val) ↔
      p ∈ RingHom.ker i.spFn := by
  intro ρ
  let _ := ρ.spFn.toAlgebra
  have hcoeff (c : K) : algebraMap K W.Fn c = i.spFn (single 0 c) :=
    i.spFn_comp_map singleZeroRingHom c
  rw [genericEquations, LinearMap.mem_ker, Finsupp.linearCombination_apply,
    RingHom.mem_ker]
  apply iff_of_eq
  congr 1
  conv_rhs => rw [← sum_coeff_single p]
  unfold Finsupp.sum
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro u _
  dsimp only
  rw [Algebra.smul_def, hcoeff]
  change i.spFn (single 0 (p.coeff u)) *
    (∏ j, i.spFn (single (Pi.basisFun ℤ α j) 1) ^ u j) = _
  rw [← torus_monomial_eval, ← map_mul, single_mul_single, zero_add, mul_one]

theorem stratum_kernel_fg (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) :
    ∃ s : Finset (AddMonoidAlgebra K (α → ℤ)), Ideal.span (s : Set _) = RingHom.ker i.spFn :=
  (isNoetherianRing_iff_ideal_fg _).mp (Algebra.FiniteType.isNoetherianRing K _)
    (RingHom.ker i.spFn)

theorem stratum_finite_differences [DecidableEq (α → ℤ)]
    (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (P : ι → AddMonoidAlgebra K (α → ℤ))
    (hP : Ideal.span (Set.range P) = RingHom.ker i.spFn)
    (accept : ι → Finset (α → ℤ) → Bool)
    (ht : ∀ j, ∀ s ⊆ (P j).coeff.support,
      accept j s = true ↔
        ofCoeff ((P j).coeff.filter (· ∈ s)) ∈ Ideal.span (Set.range P)) :
    let ρ := i ≫ Sp.map (singleZeroRingHom (R := K) (M := α → ℤ))
    letI := ρ.spFn.toAlgebra
    minimalDifferenceLattice (genericEquations K (fun j => W.atGen (stratumUnits i j).val)) =
      characterSaturation (supportDifferenceLattice (blockSupports P accept)) := by
  intro ρ
  let _ := ρ.spFn.toAlgebra
  refine finite_minimalDifferenceLattice _ P ?_ accept ?_
  · intro p
    rw [hP]
    exact stratum_equations_iff i p
  · intro j s hs
    rw [ht j s hs, hP]
    exact (stratum_equations_iff i (ofCoeff ((P j).coeff.filter (· ∈ s)))).symm

end Q474.Geometry
