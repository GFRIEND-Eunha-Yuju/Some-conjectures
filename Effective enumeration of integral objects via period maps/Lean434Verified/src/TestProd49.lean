import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose
import OAI.NumberTheory.Transcendence.Geo.Blowup.Construction

/-! # Cartier factors and the blowup of a product of centres

The local argument uses the maximal ideal in place of an explicit finite
sum. The only cancellations are by proved non-zero-divisors. On a test
scheme over the base, finite generation comes by comap, not by assuming
that the test scheme is Noetherian or the morphism flat. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false

namespace Positive.Whole.Prod49

section Ring
variable {R : Type*} [CommRing R] [IsLocalRing R] {I J : Ideal R} {c : R}

/-- If every coefficient in `a * b = c * d` were a nonunit, then
`I * J ≤ (c) * 𝔪`, forcing `1 ∈ 𝔪` by regularity of `c`. Absorb a unit
coefficient into the second factor to get an exact factorization. -/
theorem exists_mul_eq_of_span (hc : c ∈ R⁰) (e : I * J = Ideal.span {c}) :
    ∃ a ∈ I, ∃ b ∈ J, a * b = c := by
  by_contra h
  have le : I * J ≤ Ideal.span {c} * IsLocalRing.maximalIdeal R := by
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mul_mem_mul ha hb))
    refine Ideal.mem_span_singleton_mul.mpr ⟨d, ?_, hd.symm⟩
    change ¬ IsUnit d
    intro hu
    obtain ⟨t, ht⟩ := (hu.dvd : d ∣ (1 : R))
    exact h ⟨a, ha, b * t, J.mul_mem_right _ hb, by
      rw [← mul_assoc, hd, mul_assoc, ← ht, mul_one]⟩
  obtain ⟨d, hd, he⟩ := Ideal.mem_span_singleton_mul.mp (le (e.ge (Ideal.subset_span rfl)))
  have hd1 : d = 1 := (mul_cancel_left_mem_nonZeroDivisors hc).mp (he.trans (mul_one c).symm)
  exact (show ¬ IsUnit d from hd) (hd1.symm ▸ isUnit_one)

/-- No domain, Noetherian or finite generation assumption on the local ring. -/
theorem exists_regular_generator_of_mul (hc : c ∈ R⁰) (e : I * J = Ideal.span {c}) :
    ∃ a ∈ R⁰, I = Ideal.span {a} := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_mul_eq_of_span hc e
  obtain ⟨ha', hb'⟩ := mul_mem_nonZeroDivisors.mp hc
  refine ⟨a, ha', le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).mpr ha)⟩
  intro x hx
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp (e.le (Ideal.mul_mem_mul hx hb))
  exact Ideal.mem_span_singleton.mpr
    ⟨r, (mul_cancel_right_mem_nonZeroDivisors hb').mp (hr.trans (mul_right_comm a b r))⟩

theorem principalCartier_of_mul (h : PrincipalCartier (I * J)) : PrincipalCartier I := by
  obtain ⟨_, hc, e⟩ := h
  exact exists_regular_generator_of_mul hc e

end Ring

universe u v
variable {X Y Z W : Scheme.{u}} {I J K : X.IdealSheafData}
  {p : Y ⟶ X} {q : Z ⟶ X} {r : W ⟶ X} {ι : Type v} {D : ι → X.IdealSheafData}
  {s : Finset ι} {i : ι}

/-- The stalkwise argument only needs finite generation of the factor. -/
theorem isCartier_of_mul_fg (hI : I.FG) (h : (I * J).IsCartier) : I.IsCartier := by
  refine ⟨hI, fun x ↦ ?_⟩
  have hx := h.principal x
  rw [stalk_mul] at hx
  exact principalCartier_of_mul hx

variable [IsLocallyNoetherian X]

theorem isCartier_of_mul (h : (I * J).IsCartier) : I.IsCartier :=
  isCartier_of_mul_fg (fg I) h

theorem isCartier_mul_iff : (I * J).IsCartier ↔ I.IsCartier ∧ J.IsCartier :=
  ⟨fun h ↦ ⟨isCartier_of_mul h, (isCartier_of_mul h).of_mul h⟩, fun h ↦ h.1.mul h.2⟩

/-- Pull back the *product* first. Cartierness is not pulled back along
an arbitrary morphism. -/
theorem isCartier_comap_of_dvd (d : I ∣ K) (h : (K.comap p).IsCartier) :
    (I.comap p).IsCartier := by
  obtain ⟨J, rfl⟩ := d
  rw [comap_mul] at h
  exact isCartier_of_mul_fg ((fg I).comap p) h

theorem isCartier_comap_prod_iff :
    ((∏ j ∈ s, D j).comap p).IsCartier ↔ ∀ j ∈ s, ((D j).comap p).IsCartier := by
  refine ⟨fun h j hj ↦ isCartier_comap_of_dvd (Finset.dvd_prod_of_mem D hj) h, fun h ↦ ?_⟩
  rw [comap_prod]
  exact isCartier_prod h

/-- Every factor is Cartier on any model of the blowup of the product. -/
theorem factorCartier (hp : K.IsBlowup p) (d : I ∣ K) : (I.comap p).IsCartier :=
  isCartier_comap_of_dvd d hp.isCartier

/-- The comparison map to a specified model of the factor blowup. -/
def factorLift (hp : K.IsBlowup p) (hq : I.IsBlowup q) (d : I ∣ K) : Y ⟶ Z :=
  hq.lift p (factorCartier hp d)

@[reassoc]
theorem factorLift_fac (hp : K.IsBlowup p) (hq : I.IsBlowup q) (d : I ∣ K) :
    factorLift hp hq d ≫ q = p :=
  hq.lift_fac p (factorCartier hp d)

theorem factorLift_unique (hp : K.IsBlowup p) (hq : I.IsBlowup q) (d : I ∣ K)
    (g : Y ⟶ Z) (hg : g ≫ q = p) : g = factorLift hp hq d :=
  hq.unique (factorCartier hp d) hg (factorLift_fac hp hq d)

theorem factorLift_comp (hp : K.IsBlowup p) (hq : J.IsBlowup q) (hr : I.IsBlowup r)
    (e : J ∣ K) (d : I ∣ J) :
    factorLift hp hq e ≫ factorLift hq hr d = factorLift hp hr (dvd_trans d e) := by
  apply factorLift_unique
  rw [Category.assoc, factorLift_fac, factorLift_fac]

theorem prodCartier (hp : (∏ j ∈ s, D j).IsBlowup p) (hi : i ∈ s) :
    ((D i).comap p).IsCartier :=
  factorCartier hp (Finset.dvd_prod_of_mem D hi)

/-- The chosen blowup of a finite product maps to each chosen factor blowup. -/
def prodLift (D : ι → X.IdealSheafData) (hi : i ∈ s) :
    (∏ j ∈ s, D j).blowup ⟶ (D i).blowup :=
  factorLift (isBlowup_π _) (isBlowup_π _) (Finset.dvd_prod_of_mem D hi)

@[reassoc]
theorem prodLift_fac (D : ι → X.IdealSheafData) (hi : i ∈ s) :
    prodLift D hi ≫ (D i).π = (∏ j ∈ s, D j).π :=
  factorLift_fac (isBlowup_π _) (isBlowup_π _) (Finset.dvd_prod_of_mem D hi)

end Positive.Whole.Prod49
