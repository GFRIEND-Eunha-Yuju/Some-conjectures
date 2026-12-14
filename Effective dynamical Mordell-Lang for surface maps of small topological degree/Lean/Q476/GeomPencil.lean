import Mathlib

/-!
# Q476. A pencil through an exterior point

The separation equation vanishes on the affine cone over the curve.
Restricting it to a line through the exterior point rules out the case
where all linear forms through that point have proportional restrictions.
-/

namespace Q476.GeomPencil

open Polynomial

variable {K I Z : Type*} [Field K]

/-- A nonzero minor gives a linear functional separating two vectors. -/
theorem separating_form {u v : I → K} (minor : ∃ i j, u i * v j ≠ u j * v i) :
    ∃ L : Module.Dual K (I → K), L u ≠ 0 ∧ L v = 0 := by
  obtain ⟨i, j, h⟩ := minor
  refine ⟨v j • LinearMap.proj i - v i • LinearMap.proj j, ?_, ?_⟩
  · change v j * u i - v i * u j ≠ 0
    rw [mul_comm (v j), mul_comm (v i)]
    exact sub_ne_zero.mpr h
  · change v j * v i - v i * v j = 0
    exact sub_eq_zero.mpr (mul_comm _ _)

/-- A line parametrized from a point outside the equation meets the equation
at only finitely many parameter values. -/
theorem line_parameters_finite (p u : I → K) (H : MvPolynomial I K)
    (external : MvPolynomial.eval p H ≠ 0) :
    {t : K | MvPolynomial.eval (p + t • u) H = 0}.Finite := by
  let f : I → K[X] := fun i => C (p i) + X * C (u i)
  let P := MvPolynomial.aeval f H
  have formula (t : K) : P.eval t = MvPolynomial.eval (p + t • u) H := by
    have h : (fun i => aeval t (f i)) = p + t • u := by
      funext i
      simp [f]
      exact mul_comm (u i) t
    have e := MvPolynomial.comp_aeval_apply f (aeval t) H
    rw [h, MvPolynomial.aeval_eq_eval, Polynomial.coe_aeval_eq_eval] at e
    exact e
  have nonzero : P ≠ 0 := by
    intro h
    apply external
    simpa [h] using (formula 0).symm
  apply (Polynomial.finite_setOfPred_isRoot nonzero).subset
  intro t ht
  exact (formula t).trans ht

variable (x : Z → I → K) (p : I → K)
    (outside : ∀ z, ∃ i j, x z i * p j ≠ x z j * p i)
    (distinct : ∀ z w, w ≠ z → ∃ i j, x z i * x w j ≠ x z j * x w i)
    (finiteZeros : ∀ L : Module.Dual K (I → K), (∃ z, L (x z) ≠ 0) →
      {z | L (x z) = 0}.Finite)

include outside distinct finiteZeros in
/-- A hyperplane through p and the chosen curve point can be chosen not
to contain the whole curve. -/
theorem first_member [Infinite Z] (H : MvPolynomial I K)
    (vanish : ∀ (z : Z) (s : K), MvPolynomial.eval (s • x z) H = 0)
    (external : MvPolynomial.eval p H ≠ 0) (z₀ : Z) :
    ∃ L : Module.Dual K (I → K), L p = 0 ∧ L (x z₀) = 0 ∧ ∃ z, L (x z) ≠ 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_ne z₀
  obtain ⟨A, hAw, hA₀⟩ := separating_form (distinct w z₀ hw.symm)
  by_cases hAp : A p = 0
  · exact ⟨A, hAp, hA₀, w, hAw⟩
  obtain ⟨B, hB₀, hBp⟩ := separating_form (outside z₀)
  let a := (A p)⁻¹ • A
  let b := (B (x z₀))⁻¹ • B
  have ap : a p = 1 := by simp [a, hAp]
  have az : a (x z₀) = 0 := by simp [a, hA₀]
  have aw : a (x w) ≠ 0 := by simp [a, hAp, hAw]
  have bp : b p = 0 := by simp [b, hBp]
  have bz : b (x z₀) = 1 := by simp [b, hB₀]
  by_contra noForm
  have through (L : Module.Dual K (I → K)) (hp : L p = 0)
      (hz : L (x z₀) = 0) (z : Z) : L (x z) = 0 :=
    Classical.byContradiction fun hn => noForm ⟨L, hp, hz, z, hn⟩
  have line (z : Z) : x z = a (x z) • p + b (x z) • x z₀ := by
    funext i
    let L : Module.Dual K (I → K) := LinearMap.proj i - p i • a - x z₀ i • b
    have hp : L p = 0 := by simp [L, ap, bp]
    have hz : L (x z₀) = 0 := by simp [L, az, bz]
    have h := through L hp hz z
    change x z i - p i * a (x z) - x z₀ i * b (x z) = 0 at h
    change x z i = a (x z) * p i + b (x z) * x z₀ i
    linear_combination h
  have small := line_parameters_finite p (x z₀) H external
  have each (t : K) : {z | (b - t • a) (x z) = 0}.Finite := by
    apply finiteZeros
    exact ⟨z₀, by simp [bz, az]⟩
  apply Set.infinite_univ (α := Z)
  refine ((finiteZeros a ⟨w, aw⟩).union (small.biUnion fun t _ => each t)).subset ?_
  intro z _
  by_cases h : a (x z) = 0
  · exact Or.inl h
  right
  let t := (a (x z))⁻¹ * b (x z)
  have parametrized : p + t • x z₀ = (a (x z))⁻¹ • x z := by
    calc
      _ = (a (x z))⁻¹ • (a (x z) • p + b (x z) • x z₀) := by
        rw [smul_add, ← mul_smul, ← mul_smul, inv_mul_cancel₀ h, one_smul]
      _ = _ := congrArg (fun v => (a (x z))⁻¹ • v) (line z).symm
  have root : MvPolynomial.eval (p + t • x z₀) H = 0 := by
    rw [parametrized]
    exact vanish _ _
  refine Set.mem_iUnion.mpr ⟨t, Set.mem_iUnion.mpr ⟨root, ?_⟩⟩
  change b (x z) - t * a (x z) = 0
  unfold t
  rw [mul_right_comm, inv_mul_cancel₀ h, one_mul, sub_self]

include outside finiteZeros in
/-- Only finitely many points have to be avoided by the second member. -/
theorem second_member [Infinite K] (L : Module.Dual K (I → K))
    (nonzero : ∃ z, L (x z) ≠ 0) :
    ∃ M : Module.Dual K (I → K), M p = 0 ∧ ∀ z, L (x z) ≠ 0 ∨ M (x z) ≠ 0 := by
  let S := {z | L (x z) = 0}
  let : Finite S := (finiteZeros L nonzero).to_subtype
  let U := LinearMap.ker (Module.Dual.eval K (I → K) p)
  have avoids (z : S) : ∃ M ∈ U, Module.Dual.eval K (I → K) (x z.val) M ≠ 0 := by
    obtain ⟨M, hM, hp⟩ := separating_form (outside z.val)
    exact ⟨M, hp, hM⟩
  obtain ⟨M, hM, hn⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists U
    (fun z : S => Module.Dual.eval K (I → K) (x z.val)) avoids
  refine ⟨M, hM, fun z => ?_⟩
  by_cases hz : L (x z) = 0
  · exact Or.inr (hn ⟨z, hz⟩)
  · exact Or.inl hz

include outside distinct finiteZeros in
theorem exists_pencil [Infinite K] [Infinite Z] (hp : p ≠ 0) (H : MvPolynomial I K)
    (vanish : ∀ (z : Z) (s : K), MvPolynomial.eval (s • x z) H = 0)
    (external : MvPolynomial.eval p H ≠ 0) :
    ∃ L₀ L₁ L₂ : Module.Dual K (I → K),
      L₀ p ≠ 0 ∧ L₁ p = 0 ∧ L₂ p = 0 ∧
      (∀ z, L₁ (x z) ≠ 0 ∨ L₂ (x z) ≠ 0) ∧
      LinearIndependent K ![L₁ ∘ x, L₂ ∘ x] := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
  obtain ⟨z₀⟩ := (inferInstance : Nonempty Z)
  obtain ⟨L₁, hp₁, hz₁, hn⟩ := first_member x p outside distinct finiteZeros H vanish external z₀
  obtain ⟨L₂, hp₂, h⟩ := second_member x p outside finiteZeros L₁ hn
  refine ⟨LinearMap.proj i, L₁, L₂, hi, hp₁, hp₂, h, ?_⟩
  have hz₂ : L₂ (x z₀) ≠ 0 := (h z₀).resolve_left (not_not.mpr hz₁)
  rw [linearIndependent_fin2]
  constructor
  · exact fun eq => hz₂ (congrFun eq z₀)
  · intro c eq
    have h₀ : c * L₂ (x z₀) = L₁ (x z₀) := congrFun eq z₀
    have hc := (mul_eq_zero.mp (h₀.trans hz₁)).resolve_right hz₂
    obtain ⟨z, hz⟩ := hn
    have heq : c * L₂ (x z) = L₁ (x z) := congrFun eq z
    exact hz (heq.symm.trans (by rw [hc, zero_mul]))

end Q476.GeomPencil
