import Q476.ClosureCone
import Q476.GeomPencilSpace
import Q476.GeomGenericSource
import Q476.GeomGenericIterate

/-! The generic point of a unit chart of a projective cone. The
homogeneous coordinates live in the cone fraction field. Their ratios
generate the function field of the projective variety. -/

namespace Q476.GeomGenericCone

open Algo MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra

variable {L : Type*} [Field L] {d t : ℕ}
    (I : Ideal (MvPolynomial (Fin d) L)) [I.IsPrime]

abbrev F := FractionRing (MvPolynomial (Fin d) L ⧸ I)

noncomputable def x (j : Fin d) : F I := GeomPencilSpace.image I (X j)

noncomputable def ratio (j₀ j : Fin d) : F I := x I j / x I j₀

noncomputable def E (j₀ : Fin d) : IntermediateField L (F I) :=
  IntermediateField.adjoin L (Set.range (ratio I j₀))

noncomputable def f (j₀ j : Fin d) : E I j₀ :=
  ⟨ratio I j₀ j, IntermediateField.subset_adjoin L _ (Set.mem_range_self j)⟩

theorem generates (j₀ : Fin d) :
    IntermediateField.adjoin L (Set.range (f I j₀)) = ⊤ := by
  apply IntermediateField.lift_injective (E I j₀)
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem aeval_x (p : MvPolynomial (Fin d) L) :
    aeval (x I) p = GeomPencilSpace.image I p := by
  have he : aeval (x I) =
      (IsScalarTower.toAlgHom L (MvPolynomial (Fin d) L ⧸ I) (F I)).comp
        (Ideal.Quotient.mkₐ L I) := by
    ext i
    rw [aeval_X]
    rfl
  rw [he]
  rfl

theorem aeval_x_zero (p : MvPolynomial (Fin d) L) :
    aeval (x I) p = 0 ↔ p ∈ I := by
  rw [aeval_x, GeomPencilSpace.image,
    map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

theorem unit (j₀ : Fin d) (hne : x I j₀ ≠ 0) : f I j₀ j₀ = 1 :=
  Subtype.ext (div_self hne)

theorem homogeneous_test (j₀ : Fin d) (hne : x I j₀ ≠ 0)
    {q : MvPolynomial (Fin d) L} {n : ℕ} (hq : q.IsHomogeneous n) :
    aeval (f I j₀) q = 0 ↔ q ∈ I := by
  have he : (E I j₀).val (aeval (f I j₀) q) = aeval (ratio I j₀) q :=
    comp_aeval_apply (f I j₀) (E I j₀).val q
  have hr : ratio I j₀ = (x I j₀)⁻¹ • x I := by
    funext i
    change x I i / x I j₀ = (x I j₀)⁻¹ * x I i
    rw [div_eq_mul_inv, mul_comm]
  rw [← map_eq_zero_iff _ (E I j₀).val.injective]
  change (E I j₀).val (aeval (f I j₀) q) = 0 ↔ q ∈ I
  rw [he, hr,
    GeomGenericIterate.aeval_smul hq, mul_eq_zero,
    or_iff_right (pow_ne_zero n (inv_ne_zero hne)), aeval_x_zero]

/-- Both evaluations use the same homogeneous representative, even when
one takes values in a larger field. -/
theorem unit_form (M : Type*) [Field M] [Algebra L M]
    (j₀ : Fin d) (p : MvPolynomial (Fin d) L) :
    ∃ (n : ℕ) (q : MvPolynomial (Fin d) L), q.IsHomogeneous n ∧
      (∀ z : Fin d → L, z j₀ = 1 → eval z q = eval z p) ∧
      ∀ z : Fin d → M, z j₀ = 1 → aeval z q = aeval z p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, isHomogeneous_C _ a, fun _ _ => rfl, fun _ _ => rfl⟩
  | add p r hp hr =>
    obtain ⟨n, a, ha, ea, ea'⟩ := hp
    obtain ⟨m, b, hb, eb, eb'⟩ := hr
    refine ⟨n+m, a * X j₀ ^ m + b * X j₀ ^ n, ?_, ?_, ?_⟩
    · exact (ha.mul (isHomogeneous_X_pow j₀ m)).add
        (by simpa only [Nat.add_comm m n] using hb.mul (isHomogeneous_X_pow j₀ n))
    · intro z hz
      simp only [map_add, map_mul, map_pow, eval_X, hz, one_pow, mul_one, ea z hz, eb z hz]
    · intro z hz
      simp only [map_add, map_mul, map_pow, aeval_X, hz, one_pow, mul_one, ea' z hz, eb' z hz]
  | mul_X p i hp =>
    obtain ⟨n, a, ha, ea, ea'⟩ := hp
    refine ⟨n+1, a * X i, ha.mul (isHomogeneous_X L i), ?_, ?_⟩
    · intro z hz
      rw [map_mul, map_mul, ea z hz]
    · intro z hz
      rw [map_mul, map_mul, ea' z hz]

variable [DecidableEq L] {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin t → DNF (Fin d) L}

theorem x_ne_zero_on (S : Set (NormalPoint L d))
    (eq : ∀ z, z ∈ S ↔ z.val ∈ zeroLocus L I) (j₀ : Fin d)
    (least : IsLeast {i : Fin d | ∃ z ∈ S, z.val i ≠ 0} j₀) : x I j₀ ≠ 0 := by
  obtain ⟨z, hz, hn⟩ := least.1
  intro h
  have hm := (aeval_x_zero I (X j₀)).mp (by rw [aeval_X, h])
  have hv : eval z.val (X j₀ : MvPolynomial (Fin d) L) = 0 := (eq z).mp hz _ hm
  rw [eval_X] at hv
  exact hn hv

theorem source_on [IsAlgClosed L] (S : Set (NormalPoint L d))
    (hg : I.IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (eq : ∀ z, z ∈ S ↔ z.val ∈ zeroLocus L I) (j₀ : Fin d)
    (least : IsLeast {i : Fin d | ∃ z ∈ S, z.val i ≠ 0} j₀) :
    ∀ p : MvPolynomial (Fin d) L, aeval (f I j₀) p = 0 ↔
      ∀ z ∈ S, z.val j₀ = 1 → eval z.val p = 0 := by
  have hn := x_ne_zero_on I S eq j₀ least
  intro p
  obtain ⟨n,q,hq,ev,ev'⟩ := unit_form (E I j₀) j₀ p
  rw [← ev' _ (unit I j₀ hn), homogeneous_test I j₀ hn hq]
  constructor
  · intro h z hz hu
    exact (ev _ hu).symm.trans ((eq z).mp hz q h)
  · intro h
    have hprod : X j₀ * q ∈ I := by
      apply cone_mem_of_vanish I
      intro v hv
      by_cases hzero : v = 0
      · simp [hzero]
      obtain ⟨z, hz, a, rfl⟩ := cone_normalize I hg v hv hzero
      rw [map_mul, eval_X, Pi.smul_apply, smul_eq_mul, hq.eval_smul]
      by_cases hj : z.val j₀ = 0
      · rw [hj, mul_zero, zero_mul]
      have hs := (eq z).mpr hz
      have hu := (GeomLegalChart.one_iff_ne_zero least z hs).mpr hj
      rw [ev _ hu, h z hs hu, mul_zero, mul_zero]
    refine ((inferInstance : I.IsPrime).mem_or_mem hprod).resolve_left ?_
    intro hX
    have hx := (aeval_x_zero I _).mpr hX
    rw [aeval_X] at hx
    exact hn hx

theorem x_ne_zero (g : ProjectiveLoci charts components)
    (eq : ∀ z, z ∈ g.surface ↔ z.val ∈ zeroLocus L I) (j₀ : Fin d)
    (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀) : x I j₀ ≠ 0 :=
  x_ne_zero_on I g.surface eq j₀ least

theorem source [IsAlgClosed L] (g : ProjectiveLoci charts components)
    (hg : I.IsHomogeneous (homogeneousSubmodule (Fin d) L))
    (eq : ∀ z, z ∈ g.surface ↔ z.val ∈ zeroLocus L I) (j₀ : Fin d)
    (least : IsLeast {i : Fin d | ∃ z ∈ g.surface, z.val i ≠ 0} j₀) :
    GeomGenericSource.Generic g j₀ (f I j₀) :=
  source_on I g.surface hg eq j₀ least

end Q476.GeomGenericCone
