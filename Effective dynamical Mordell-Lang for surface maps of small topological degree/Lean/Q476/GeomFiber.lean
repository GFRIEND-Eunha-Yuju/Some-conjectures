import Mathlib

/-!
# Q476, §4. Degrees of inverse-image curves

The algebra for the second projection is obtained by restricting the full graph
to the local ring of the generic point of the image curve. The geometric inputs
are finiteness there, torsion-freeness, generic rank, identification of the
branch with a point of the special fiber, and the projection degree formulas.
The algebra below works over any PID. It does not assume normality of the graph.
-/

namespace Q476.GeomFiber

/-- A single residue degree is at most the full weighted sum, including
when the fiber is nonreduced. Only this branch needs positive multiplicity. -/
theorem residue_degree_le_of_weighted_sum {ι : Type*} [Fintype ι]
    (multiplicity residueDegree : ι → ℕ) {genericDegree : ℕ}
    (total : ∑ i, multiplicity i * residueDegree i = genericDegree)
    (branch : ι) (positive : 0 < multiplicity branch) :
    residueDegree branch ≤ genericDegree := by
  calc
    residueDegree branch ≤ multiplicity branch * residueDegree branch :=
      Nat.le_mul_of_pos_left _ positive
    _ ≤ ∑ i, multiplicity i * residueDegree i :=
      Finset.single_le_sum (f := fun i => multiplicity i * residueDegree i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ branch)
    _ = genericDegree := total

section SpecialFiber

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.IsTorsionFree R S]

/-- Over a PID the finite torsion-free module is free, hence flat. The
ramification indices here are lengths, including on a singular graph. -/
theorem special_fiber_sum [Fintype (p.primesOver S)] {b L : ℕ}
    (generic : Module.finrank R S = b ^ L) :
    ∑ q : p.primesOver S, q.1.ramificationIdx R * q.1.inertiaDeg R = b ^ L := by
  letI : Module.Free R S := Module.free_of_finite_type_torsion_free'
  exact (Ideal.sum_ramification_inertia_eq_finrank p S).trans generic

/-- Bound for a branch dominating the target curve. -/
theorem branch_degree_le {b L : ℕ}
    (generic : Module.finrank R S = b ^ L) (branch : p.primesOver S) :
    branch.1.inertiaDeg R ≤ b ^ L := by
  letI : Fintype (p.primesOver S) :=
    (Algebra.QuasiFinite.finite_primesOver (S := S) p).fintype
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite R S
  exact residue_degree_le_of_weighted_sum
    (fun q : p.primesOver S => q.1.ramificationIdx R)
    (fun q : p.primesOver S => q.1.inertiaDeg R)
    (special_fiber_sum p S generic) branch (Ideal.ramificationIdx_pos R branch.1)

end SpecialFiber

/-- A second proof, using an ideal quotient of the special fiber. It applies
to every ideal, so choosing the maximal ideal of the branch suffices. -/
theorem quotient_degree_le {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (S : Type*) [CommRing S] [Algebra R S] [Module.Finite R S]
    [Module.IsTorsionFree R S] (k : Type*) [Field k] [Algebra R k]
    (I : Ideal (TensorProduct R k S)) {b L : ℕ}
    (generic : Module.finrank R S = b ^ L) :
    Module.finrank k ((TensorProduct R k S) ⧸ I) ≤ b ^ L := by
  letI : Module.Free R S := Module.free_of_finite_type_torsion_free'
  calc
    Module.finrank k ((TensorProduct R k S) ⧸ I) ≤ Module.finrank k (TensorProduct R k S) :=
      LinearMap.finrank_le_finrank_of_surjective
        (f := (Ideal.Quotient.mkₐ k I).toLinearMap) (Ideal.Quotient.mkₐ_surjective k I)
    _ = Module.finrank R S := Module.finrank_baseChange
    _ = b ^ L := generic

/-- The second hyperplane degree is zero on a contracted branch. Otherwise
it is the degree of the map to the image times the degree of the image. -/
theorem second_degree_le {b L Δ second : ℕ}
    (projection : second = 0 ∨ ∃ mapDegree imageDegree : ℕ,
      second = mapDegree * imageDegree ∧ mapDegree ≤ b ^ L ∧ imageDegree ≤ Δ) :
    second ≤ b ^ L * Δ := by
  rcases projection with contracted | ⟨mapDegree, imageDegree, formula, bound, image⟩
  · rw [contracted]
    exact Nat.zero_le _
  · rw [formula]
    exact Nat.mul_le_mul bound image

/-- The signed degree of O(b^L Δ + 1, -1) is at least one. -/
theorem twist_degree_ge_one {b L Δ first second : ℕ}
    (firstPositive : 0 < first) (secondBound : second ≤ b ^ L * Δ) :
    1 ≤ ((b ^ L * Δ + 1 : ℕ) : ℤ) * first - second := by
  have bound : second + 1 ≤ (b ^ L * Δ + 1) * first :=
    (Nat.succ_le_succ secondBound).trans (Nat.le_mul_of_pos_right _ firstPositive)
  rw [le_sub_iff_add_le, add_comm]
  exact_mod_cast bound

/-- Contracted branches require no local algebra at the target point. -/
theorem contracted_twist_degree_ge_one (b L Δ : ℕ) {first second : ℕ}
    (firstPositive : 0 < first) (contracted : second = 0) :
    1 ≤ ((b ^ L * Δ + 1 : ℕ) : ℤ) * first - second :=
  twist_degree_ge_one firstPositive (second_degree_le (Or.inl contracted))

/-- For a noncontracted branch the local computation gives exactly the
upper bound needed for the signed degree, even in the equality case. -/
theorem dominant_twist_degree_ge_one
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.IsTorsionFree R S]
    (branch : p.primesOver S) {b L Δ first second imageDegree : ℕ}
    (generic : Module.finrank R S = b ^ L) (firstPositive : 0 < first)
    (formula : second = branch.1.inertiaDeg R * imageDegree)
    (image : imageDegree ≤ Δ) :
    1 ≤ ((b ^ L * Δ + 1 : ℕ) : ℤ) * first - second := by
  apply twist_degree_ge_one firstPositive
  exact second_degree_le (Or.inr ⟨_, _, formula, branch_degree_le p S generic branch, image⟩)

/-- The generic degree can be supplied as the degree of the extension
of function fields of the surface and the full graph. -/
theorem dominant_twist_degree_from_function_fields
    {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (p : Ideal R) [p.IsPrime] (S : Type*) [CommRing S] [IsDomain S] [Algebra R S]
    [Module.Finite R S] [Module.IsTorsionFree R S]
    (K F : Type*) [Field K] [Field F] [Algebra R K] [Algebra S F] [Algebra R F]
    [Algebra K F] [IsScalarTower R K F] [IsScalarTower R S F]
    [IsFractionRing R K] [IsFractionRing S F]
    (branch : p.primesOver S) {b L Δ first second imageDegree : ℕ}
    (generic : Module.finrank K F = b ^ L) (firstPositive : 0 < first)
    (formula : second = branch.1.inertiaDeg R * imageDegree)
    (image : imageDegree ≤ Δ) :
    1 ≤ ((b ^ L * Δ + 1 : ℕ) : ℤ) * first - second :=
  dominant_twist_degree_ge_one p S branch
    ((IsFractionRing.finrank_eq R K S F).symm.trans generic) firstPositive formula image

end Q476.GeomFiber
