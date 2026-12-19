import Q478.DyadicIntegral
import Q478.KummerForms

/-!
# The twelve rational classes of integral square-trivialized lines

The elementary generator lemmas below are ported from ExtraTwelveLine and
ExtraTwelveIsometry of the pinned Q478 bridge. This proof works directly with the
subring of ℚ. It treats every invertible module, including lines without a chosen
basis. The result concerns the algebraic model of Kummer data (a line together with
a trivialization of its tensor square).
-/
namespace Q478.Twelve.Lines
open scoped TensorProduct
noncomputable section
set_option maxHeartbeats 1600000

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem scalar_unit (e : R ≃ₗ[R] R) : IsUnit (e 1) := by
  refine isUnit_iff_exists_inv.mpr ⟨e.symm 1, ?_⟩
  rw [mul_comm, ← smul_eq_mul, ← e.map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]

theorem value_unit (α : (M ⊗[R] M) ≃ₗ[R] R) (e : R ≃ₗ[R] M) :
    IsUnit (α (e 1 ⊗ₜ[R] e 1)) := by
  have h := scalar_unit (((TensorProduct.lid R R).symm.trans
    (TensorProduct.congr e e)).trans α)
  simpa only [LinearEquiv.trans_apply, TensorProduct.lid_symm_apply,
    TensorProduct.congr_tmul] using h

/-- The coefficients of all generators of a line with a fixed trivialization
of its tensor square are precisely one coset of the squares of units. -/
theorem generator_iff (α : (M ⊗[R] M) ≃ₗ[R] R) (e : R ≃ₗ[R] M) (a : R) :
    (∃ f : R ≃ₗ[R] M, a = α (f 1 ⊗ₜ[R] f 1)) ↔
      ∃ u : R, IsUnit u ∧ a = α (e 1 ⊗ₜ[R] e 1) * u^2 := by
  have eval (u : R) :
      α (e u ⊗ₜ[R] e u) = α (e 1 ⊗ₜ[R] e 1) * u^2 := by
    have hu : e u = u • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
    rw [hu, TensorProduct.smul_tmul_smul, α.map_smul, smul_eq_mul, sq, mul_comm]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨e.symm (f 1), scalar_unit (f.trans e.symm), ?_⟩
    rw [← eval, e.apply_symm_apply]
  · rintro ⟨u, ⟨v, rfl⟩, rfl⟩
    let g : R ≃ₗ[R] R := LinearEquiv.smulOfUnit v
    have hg : g 1 = (v : R) := by
      change (v : R) * 1 = (v : R)
      exact mul_one _
    refine ⟨g.trans e, ?_⟩
    rw [LinearEquiv.trans_apply, hg, eval (v : R)]

variable {N : Type*} [AddCommGroup N] [Module R N]

theorem line_isometry_iff (α : (M ⊗[R] M) ≃ₗ[R] R) (β : (N ⊗[R] N) ≃ₗ[R] R)
    (e : R ≃ₗ[R] M) (f : R ≃ₗ[R] N) :
    (∃ g : M ≃ₗ[R] N, ∀ x y : M, α (x ⊗ₜ[R] y) = β (g x ⊗ₜ[R] g y)) ↔
    ∃ u : R, IsUnit u ∧ α (e 1 ⊗ₜ[R] e 1) = β (f 1 ⊗ₜ[R] f 1) * u^2 := by
  rw [← generator_iff β f]
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨e.trans g, hg _ _⟩
  · rintro ⟨k, hk⟩
    refine ⟨e.symm.trans k, ?_⟩
    intro x y
    obtain ⟨r, rfl⟩ := e.surjective x
    obtain ⟨s, rfl⟩ := e.surjective y
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    have he (a : R) : e a = a • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
    have hκ (a : R) : k a = a • k 1 := by rw [← k.map_smul, smul_eq_mul, mul_one]
    rw [he r, he s, hκ r, hκ s, TensorProduct.smul_tmul_smul,
      TensorProduct.smul_tmul_smul, α.map_smul, β.map_smul, hk]

theorem line_realizes_unit (u : R) (hu : IsUnit u) :
    ∃ α : (R ⊗[R] R) ≃ₗ[R] R, α (1 ⊗ₜ[R] 1) = u := by
  obtain ⟨v, rfl⟩ := hu
  let g : R ≃ₗ[R] R := LinearEquiv.smulOfUnit v
  refine ⟨(TensorProduct.lid R R).trans g, ?_⟩
  rw [LinearEquiv.trans_apply, TensorProduct.lid_tmul, one_smul]
  change (v : R) * 1 = (v : R)
  exact mul_one _

/-- Equality of the associated equivariant root algebras detects line isometries. -/
theorem isometry_iff_kummer (α : (M ⊗[R] M) ≃ₗ[R] R) (β : (N ⊗[R] N) ≃ₗ[R] R)
    (e : R ≃ₗ[R] M) (f : R ≃ₗ[R] N) :
    (∃ g : M ≃ₗ[R] N, ∀ x y : M, α (x ⊗ₜ[R] y) = β (g x ⊗ₜ[R] g y)) ↔
      KummerIso (α (e 1 ⊗ₜ[R] e 1)) (β (f 1 ⊗ₜ[R] f 1)) := by
  rw [line_isometry_iff α β e f, kummerIso_iff_unit]
  constructor
  · rintro ⟨u, ⟨v, rfl⟩, h⟩
    exact ⟨v, h⟩
  · rintro ⟨u, h⟩
    exact ⟨u, u.isUnit, h⟩

abbrev D := DyadicInt

/-- A basis exists over the actual dyadic ring, without extending scalars. -/
theorem basis_exists (P : Type*) [AddCommGroup P] [Module D P] [Module.Invertible D P] :
    Nonempty (D ≃ₗ[D] P) := by
  let _ : IsPrincipalIdealRing D := dyadicSubalgebra_pid
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.mp (inferInstance : Module.Free D P)
  exact ⟨e.symm⟩

/-- A rational form extends if the generic equation comes from a square-trivialized line.
No choice of basis, unit coefficient, or list representative is fixed by this predicate. -/
def Extends (x : ℚ) : Prop :=
  ∃ (P : Type) (_ : AddCommGroup P) (_ : Module D P) (_ : Module.Invertible D P)
    (α : (P ⊗[D] P) ≃ₗ[D] D) (e : D ≃ₗ[D] P),
    KummerIso x ((α (e 1 ⊗ₜ[D] e 1) : D) : ℚ)

theorem extends_iff (x : ℚ) : Extends x ↔ IntegralSquareClass x := by
  constructor
  · rintro ⟨P,_,_,_,α,e,h⟩
    have hu := value_unit α e
    exact ⟨_, ⟨hu.unit, congrArg (fun z : D => (z : ℚ)) hu.unit_spec⟩,
      (kummerIso_iff _ _).mp h⟩
  · rintro ⟨a,⟨u,rfl⟩,ha⟩
    obtain ⟨α,hα⟩ := line_realizes_unit (u : D) u.isUnit
    refine ⟨D, inferInstance, inferInstance, inferInstance, α, LinearEquiv.refl D D, ?_⟩
    change KummerIso x ((α (1 ⊗ₜ[D] 1) : D) : ℚ)
    rw [hα]
    exact (kummerIso_iff _ _).mpr ha

/-- Classification by *rational* equivariant isomorphism, including nonunit rational
coefficients in the same class as integral forms. -/
theorem classifies (t x : ℚ) :
    IntegralParameter t ∧ Extends x ↔
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ KummerIso x p.2 := by
  simp_rw [extends_iff, kummerIso_iff]
  exact integral_squareClass_iff t x

/-- The representative works simultaneously in every integral basis. -/
theorem all_bases (t : ℚ) (ht : IntegralParameter t)
    {P : Type} [AddCommGroup P] [Module D P] [Module.Invertible D P]
    (α : (P ⊗[D] P) ≃ₗ[D] D) :
    ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧
      ∀ f : D ≃ₗ[D] P, KummerIso ((α (f 1 ⊗ₜ[D] f 1) : D) : ℚ) p.2 := by
  obtain ⟨e⟩ := basis_exists P
  have hu := value_unit α e
  have hc : IntegralUnit ((α (e 1 ⊗ₜ[D] e 1) : D) : ℚ) :=
    ⟨hu.unit, congrArg (fun z : D => (z : ℚ)) hu.unit_spec⟩
  obtain ⟨p,⟨hp,hpt,q,hq,he⟩,uniq⟩ := dyadicIntegral_exactly_once t _ ht hc
  refine ⟨p,⟨hp,hpt,?_⟩,?_⟩
  · intro f
    obtain ⟨u,hu',h⟩ := (generator_iff α e _).mp ⟨f,rfl⟩
    refine (kummerIso_iff _ _).mpr ⟨q * (u : ℚ), mul_ne_zero hq (hu'.map dyadicRing.val).ne_zero, ?_⟩
    rw [h, Subalgebra.coe_mul, Subalgebra.coe_pow, he, mul_pow, mul_assoc]
  · rintro p' ⟨hm,he',hf⟩
    exact uniq p' ⟨hm,he',(kummerIso_iff _ _).mp (hf e)⟩

/-- Exact specification for the explicit list in Example 5.2. -/
theorem twelve_classes :
    representatives.length = 12 ∧ representatives.Nodup ∧
    (∀ p ∈ representatives, IntegralParameter p.1 ∧ Extends p.2 ∧ legendreJ p.1 = 1728) ∧
    ∀ t x : ℚ, IntegralParameter t ∧ Extends x ↔
      ∃! p : ℚ × ℚ, p ∈ representatives ∧ p.1 = t ∧ KummerIso x p.2 := by
  refine ⟨list_check.1,list_check.2,?_,classifies⟩
  rintro ⟨t,x⟩ h
  obtain ⟨ht,hx,hj⟩ := integral_listed_valid t x h
  exact ⟨ht, (extends_iff x).mpr ⟨x,hx,1,one_ne_zero,by simp⟩, hj⟩

#print axioms twelve_classes
#print axioms all_bases
#print axioms isometry_iff_kummer
end
end Q478.Twelve.Lines
