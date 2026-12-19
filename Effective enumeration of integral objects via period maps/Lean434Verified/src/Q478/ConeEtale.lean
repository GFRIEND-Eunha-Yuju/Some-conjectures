import Q478.ConeQuotient

/-!
# The étale double cover in §7

For an anti-invariant `z` of an involution, the pullback over `D(z²)` has
basis `1,z` over the localized fixed ring.  In this basis `z²` is a scalar
unit, so `2z dz = 0` kills the module of relative differentials.
-/

noncomputable section

namespace Q478.Cone.QuotientModel

open scoped TensorProduct

namespace DoubleCover

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T]

/-- A finite étale algebra with the specified basis, including the degenerate
case of an empty principal open. -/
def WithBasis (R : Type*) {T : Type*} [CommRing R] [CommRing T] [Algebra R T] (z : T) : Prop :=
  Module.Finite R T ∧ Algebra.Etale R T ∧
    ∃ e : Module.Basis (Fin 2) R T, e 0 = 1 ∧ e 1 = z

theorem WithBasis.finrank [Nontrivial R] {z : T} (h : WithBasis R z) :
    Module.finrank R T = 2 := by
  obtain ⟨e, _, _⟩ := h.2.2
  rw [Module.finrank_eq_card_basis e, Fintype.card_fin]

private theorem of_decomposition (σ : T →ₐ[R] T) (z : T) (q : R)
    (hinj : Function.Injective (algebraMap R T)) (h2 : IsUnit (2 : R))
    (hq : IsUnit q) (hsq : z ^ 2 = algebraMap R T q) (hz : σ z = -z)
    (hdec : ∀ x : T, ∃ a b : R, a • (1 : T) + b • z = x) : WithBasis R z := by
  have h2' : IsUnit (2 : T) := by simpa only [map_ofNat] using h2.map (algebraMap R T)
  have hu : IsUnit z := by
    have h := hq.map (algebraMap R T)
    rw [← hsq, sq, IsUnit.mul_iff] at h
    exact h.1
  have hli : LinearIndependent R ![(1 : T), z] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    have h' := congrArg σ h
    simp only [map_add, map_smul, map_one, map_zero, hz, smul_neg] at h'
    simp only [Algebra.smul_def, mul_one] at h h'
    have ha : algebraMap R T a = 0 := by
      apply h2'.mul_left_cancel
      linear_combination h + h'
    have hb : algebraMap R T b = 0 := by
      apply hu.mul_right_cancel
      rw [ha, zero_add] at h
      rw [h, zero_mul]
    exact ⟨hinj (ha.trans (map_zero _).symm), hinj (hb.trans (map_zero _).symm)⟩
  have hspan : ⊤ ≤ Submodule.span R (Set.range ![(1 : T), z]) := by
    intro x _
    obtain ⟨a, b, rfl⟩ := hdec x
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩))
  let e := Module.Basis.mk hli hspan
  have he : ∀ i, e i = ![(1 : T), z] i := Module.Basis.mk_apply _ _
  have : Module.Finite R T := Module.Finite.of_basis e
  have : Module.Free R T := Module.Free.of_basis e
  have : Module.FinitePresentation R T := Module.finitePresentation_of_projective R T
  have : Algebra.FormallyUnramified R T := by
    let D := KaehlerDifferential.D R T
    have hdz : D z = 0 := by
      apply (h2'.mul hu).smul_eq_zero.mp
      rw [two_mul, add_smul, ← D.leibniz, ← sq, hsq, D.map_algebraMap]
    rw [Algebra.formallyUnramified_iff]
    suffices (⊤ : Submodule T (KaehlerDifferential R T)) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun y ↦ this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, b, rfl⟩ := hdec x
    change D _ = 0
    rw [← Algebra.algebraMap_eq_smul_one, Algebra.smul_def, map_add, D.leibniz,
      D.map_algebraMap, D.map_algebraMap, hdz, smul_zero, smul_zero, add_zero, add_zero]
  exact ⟨inferInstance, Algebra.Etale.of_formallyUnramified_of_flat, e, he 0, he 1⟩

section BaseChange

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (σ : B →ₐ[A] B) (hσ : Function.Involutive σ)
    (hfixed : ∀ x, σ x = x → ∃ a, algebraMap A B a = x)
    (u : B) (hu : σ u = -u) (q : A) (hsq : u ^ 2 = algebraMap A B q)

include hσ hfixed hu hsq in
/-- Clear denominators before localizing.  The two numerators are the trace
and the product of two anti-invariants. -/
private theorem clear_denominators (x : B) :
    ∃ a b : A, algebraMap A B a + algebraMap A B b * u = algebraMap A B (2 * q) * x := by
  obtain ⟨a, ha⟩ := hfixed (x + σ x) (by rw [map_add, hσ, add_comm])
  obtain ⟨b, hb⟩ := hfixed ((x - σ x) * u) (by rw [map_mul, map_sub, hσ, hu]; ring)
  refine ⟨q * a, b, ?_⟩
  rw [map_mul, map_mul, map_ofNat, ha, hb, ← hsq]
  ring

variable (S : Type*) [CommRing S] [Algebra A S]

include hσ hfixed hu hsq in
private theorem decompose (hden : IsUnit (algebraMap A S (2 * q))) (x : S ⊗[A] B) :
    ∃ a b : S, a • (1 : S ⊗[A] B) + b • ((1 : S) ⊗ₜ[A] u) = x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨c, d, rfl⟩ := hy
    exact ⟨a + c, b + d, by rw [add_smul, add_smul, add_add_add_comm]⟩
  | tmul r x =>
    obtain ⟨a,b,h⟩ := clear_denominators σ hσ hfixed u hu q hsq x
    let j : B →ₐ[A] S ⊗[A] B := Algebra.TensorProduct.includeRight
    have hj (a : A) : j (algebraMap A B a) = algebraMap S (S ⊗[A] B) (algebraMap A S a) :=
      (j.commutes a).trans (IsScalarTower.algebraMap_apply A S _ a)
    have he := congrArg j h
    rw [map_add, map_mul, map_mul, hj, hj, hj, ← Algebra.smul_def, ← Algebra.smul_def,
      Algebra.algebraMap_eq_smul_one] at he
    let k := r * ↑hden.unit⁻¹
    refine ⟨k * algebraMap A S a, k * algebraMap A S b, ?_⟩
    change _ + _ • j u = _
    rw [mul_smul k (algebraMap A S a), mul_smul k (algebraMap A S b), ← smul_add, he, ← mul_smul, show k * algebraMap A S (2 * q) = r by
      unfold k; rw [mul_assoc, hden.val_inv_mul, mul_one]]
    change r • ((1 : S) ⊗ₜ[A] x) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

include hσ hfixed in
/-- Taking the trace after scalar extension is twice the identity on the
base.  This makes the argument work even for nonflat fibres. -/
private theorem injective_after_baseChange (hinj : Function.Injective (algebraMap A B))
    (h2 : IsUnit (2 : A)) : Function.Injective (algebraMap S (S ⊗[A] B)) := by
  have ht (x : B) := hfixed (x + σ x) (by rw [map_add, hσ, add_comm])
  choose f hf using ht
  let tr : B →ₗ[A] A :=
    { toFun := f
      map_add' x y := hinj (by rw [map_add, hf, hf, hf, map_add]; abel)
      map_smul' a x := hinj (by
        change algebraMap A B (f (a • x)) = algebraMap A B (a * f x)
        rw [map_mul, hf, hf, map_smul, ← smul_add, Algebra.smul_def]) }
  have ht1 : tr 1 = 2 := by
    apply hinj
    change algebraMap A B (f 1) = _
    rw [hf, map_one, map_ofNat, one_add_one_eq_two]
  let g := (TensorProduct.rid A S).toLinearMap.comp (tr.lTensor S)
  have hg (r : S) : g (algebraMap S (S ⊗[A] B) r) = (2 : A) • r := by
    change (TensorProduct.rid A S) (tr.lTensor S (r ⊗ₜ[A] (1 : B))) = _
    rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, ht1]
  intro r s h
  apply h2.smul_left_cancel.mp
  rw [← hg, ← hg, h]

include hσ hfixed hu hsq in
/-- The double cover after *any* base change inverting the chosen square. -/
theorem baseChange (hinj : Function.Injective (algebraMap A B))
    (h2 : IsUnit (2 : A)) (hq : IsUnit (algebraMap A S q)) :
    WithBasis S ((1 : S) ⊗ₜ[A] u) := by
  have h2' : IsUnit (2 : S) := by simpa only [map_ofNat] using h2.map (algebraMap A S)
  refine of_decomposition (Algebra.TensorProduct.map (AlgHom.id S S) σ) _
    (algebraMap A S q) ?_ h2' hq ?_ ?_ (decompose σ hσ hfixed u hu q hsq S ?_)
  · exact injective_after_baseChange σ hσ hfixed S hinj h2
  · rw [Algebra.TensorProduct.tmul_pow, one_pow, hsq,
        ← Algebra.TensorProduct.algebraMap_apply', IsScalarTower.algebraMap_apply A S]
  · rw [Algebra.TensorProduct.map_tmul, map_one, hu, TensorProduct.tmul_neg]
  · rw [map_mul, map_ofNat]
    exact h2'.mul hq

end BaseChange

section Localization

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- A principal open of the base, pulled back along the quotient. -/
abbrev Pullback (B : Type*) [CommRing B] [Algebra A B] (q : A) := Localization.Away q ⊗[A] B

/-- A finite étale double cover with basis `1,u` over the principal open `D(q)`. -/
abbrev OnOpen (q : A) (u : B) :=
  WithBasis (Localization.Away q) ((1 : Localization.Away q) ⊗ₜ[A] u)

theorem etale_localization (q : A) (u : B)
    (h : WithBasis (Localization.Away q) ((1 : Localization.Away q) ⊗ₜ[A] u)) :
    Algebra.Etale A (Localization.Away (algebraMap A B q)) := by
  have : Algebra.Etale A (Localization.Away q) := .of_isLocalizationAway q
  have : Algebra.Etale (Localization.Away q) (Pullback B q) := h.2.1
  have : Algebra.Etale A (Pullback B q) := Algebra.Etale.comp A (Localization.Away q) _
  let := Algebra.TensorProduct.rightAlgebra (R := A) (A := Localization.Away q) (B := B)
  exact Algebra.Etale.of_equiv
    ((IsLocalization.Away.tensorRightEquiv B q (Localization.Away q)).restrictScalars A)

end Localization

section Invariants

variable {L B : Type*} [CommRing L] [CommRing B] [Algebra L B]

/-- The fixed ring here is the actual equalizer, so the only geometric
input beyond involutivity is a sign-changing function. -/
theorem fixed_baseChange (σ : B →ₐ[L] B) (hσ : σ.comp σ = AlgHom.id L B)
    (A : Subalgebra L B) (hA : ∀ x, x ∈ A ↔ σ x = x) (h2 : IsUnit (2 : A))
    (u : B) (hu : σ u = -u) (q : A) (hsq : u ^ 2 = q.val)
    (S : Type*) [CommRing S] [Algebra A S] (hq : IsUnit (algebraMap A S q)) :
    WithBasis S ((1 : S) ⊗ₜ[A] u) := by
  let τ : B →ₐ[A] B := { σ.toRingHom with commutes' := fun a ↦ (hA _).mp a.property }
  exact baseChange τ (fun x ↦ AlgHom.congr_fun hσ x)
    (fun x h ↦ ⟨⟨x, (hA x).mpr h⟩, rfl⟩) u hu q hsq S Subtype.val_injective h2 hq

end Invariants

section Glue

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

/-- Two comaximal invariant squares suffice for étaleness on the entire chart. -/
theorem etale_of_pair (q r : A) (u v : B) (hqr : IsCoprime q r)
    (hq : WithBasis (Localization.Away q) ((1 : Localization.Away q) ⊗ₜ[A] u))
    (hr : WithBasis (Localization.Away r) ((1 : Localization.Away r) ⊗ₜ[A] v)) :
    Algebra.Etale A B := by
  rw [← RingHom.etale_algebraMap]
  apply RingHom.Etale.ofLocalizationSpanTarget (algebraMap A B)
    {algebraMap A B q, algebraMap A B r}
  · obtain ⟨a, b, h⟩ := hqr.map (algebraMap A B)
    rw [Ideal.eq_top_iff_one, ← h]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ a (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ b (Ideal.subset_span (by simp)))
  · rintro ⟨f, hf⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap]
      exact etale_localization q u hq
    · rw [← IsScalarTower.algebraMap_eq, RingHom.etale_algebraMap]
      exact etale_localization r v hr

open AlgebraicGeometry

/-- The scheme morphism attached to a finite étale algebra. -/
theorem spec_finite_etale (hfin : Module.Finite A B) (het : Algebra.Etale A B) :
    IsFinite (Spec.algebraMap A B) ∧ Etale (Spec.algebraMap A B) := by
  constructor
  · exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr hfin)
  · exact (HasRingHomProperty.Spec_iff (P := @Etale) (Q := @RingHom.Etale)).mpr
      (RingHom.etale_algebraMap.mpr het)

end Glue

end DoubleCover

section Original

open DoubleCover Q478.Branch

/-- The sign coordinates of the original involution. -/
inductive AntiCoord where
  | time | c | d

def anti : AntiCoord → Cover parameter
  | .time => 2 * coord parameter .t - 1
  | .c => coord parameter .c
  | .d => coord parameter .d

def aCoord : QuotientRing := ⟨coord parameter .a, reflection_coord _ _⟩

def bCoord : QuotientRing := ⟨coord parameter .b, reflection_coord _ _⟩

/-- The equations of the cone express the three squares on the quotient. -/
def signSquare : AntiCoord → QuotientRing
  | .time => 1 - 4 * sCoord
  | .c => aCoord ^ 2 + bCoord ^ 2
  | .d => aCoord ^ 2 + 2 * bCoord ^ 2

theorem reflection_anti (i : AntiCoord) : reflection parameter (anti i) = -anti i := by
  cases i <;> simp only [anti, map_sub, map_mul, map_ofNat, map_one, reflection_coord, flipCoords]
  ring

theorem anti_sq (i : AntiCoord) : anti i ^ 2 = (signSquare i).val := by
  cases i with
  | time =>
    change (2 * coord parameter .t - 1) ^ 2 = 1 - 4 * algebraMap Laurent (Cover parameter) parameter
    linear_combination -4 * (coord_equations parameter).1
  | c => exact (coord_equations parameter).2.1
  | d => exact (coord_equations parameter).2.2.1

theorem quotient_two_unit : IsUnit (2 : QuotientRing) := by
  simpa only [map_ofNat] using two_unit.map (algebraMap sixthRing QuotientRing)

/-- Over any test algebra where one square is invertible, the actual cover
is finite étale with basis `1, 2t-1`, `1, c` or `1, d`, respectively. -/
theorem quotient_baseChange (i : AntiCoord) (S : Type*) [CommRing S] [Algebra QuotientRing S]
    (hq : IsUnit (algebraMap QuotientRing S (signSquare i))) :
    WithBasis S ((1 : S) ⊗ₜ[QuotientRing] anti i) :=
  fixed_baseChange (reflection parameter) (reflection_sq parameter) (invariantRing parameter)
    (fun _ ↦ Iff.rfl) quotient_two_unit _ (reflection_anti i) _ (anti_sq i) S hq

/-- Three principal opens on the original quotient. -/
theorem quotient_principal (i : AntiCoord) :
    OnOpen (signSquare i) (anti i) :=
  quotient_baseChange i (Localization.Away (signSquare i))
    (IsLocalization.Away.algebraMap_isUnit (signSquare i))

open AlgebraicGeometry in
/-- The morphism on the affine base change to each principal open. -/
theorem quotient_principal_spec (i : AntiCoord) :
    let f := Spec.algebraMap (Localization.Away (signSquare i))
      (Pullback (Cover parameter) (signSquare i))
    IsFinite f ∧ Etale f :=
  spec_finite_etale (quotient_principal i).1 (quotient_principal i).2.1

/-- The three opens cover all primes except the vertex over `4s = 1`.
This is an assertion about primes of the invariant ring itself. -/
theorem quotient_principal_cover (p : PrimeSpectrum QuotientRing) :
    (∃ i, p ∈ PrimeSpectrum.basicOpen (signSquare i)) ↔
      1 - 4 * sCoord ∉ p.asIdeal ∨ aCoord ∉ p.asIdeal ∨ bCoord ∉ p.asIdeal := by
  simp only [PrimeSpectrum.mem_basicOpen]
  constructor
  · rintro ⟨i, hi⟩
    by_contra! h
    obtain ⟨ht, ha, hb⟩ := h
    have ha' := p.asIdeal.pow_mem_of_mem ha 2 (by decide)
    have hb' := p.asIdeal.pow_mem_of_mem hb 2 (by decide)
    apply hi
    cases i with
    | time => exact ht
    | c => exact p.asIdeal.add_mem ha' hb'
    | d => exact p.asIdeal.add_mem ha' (p.asIdeal.mul_mem_left 2 hb')
  · intro h
    by_contra! H
    have hc : aCoord ^ 2 + bCoord ^ 2 ∈ p.asIdeal := H .c
    have hd : aCoord ^ 2 + 2 * bCoord ^ 2 ∈ p.asIdeal := H .d
    have hb : bCoord ^ 2 ∈ p.asIdeal := by
      convert p.asIdeal.sub_mem hd hc using 1
      ring
    have ha : aCoord ^ 2 ∈ p.asIdeal := by simpa using p.asIdeal.sub_mem hc hb
    exact h.elim (fun ht ↦ ht (H .time)) (fun h' ↦ h'.elim
      (fun na ↦ na (p.isPrime.mem_of_pow_mem 2 ha)) (fun nb ↦ nb (p.isPrime.mem_of_pow_mem 2 hb)))

/-- At every prime over the stated open, the original quotient map is étale. -/
theorem quotient_etale_off_branch (p : PrimeSpectrum (Cover parameter))
    (h : 1 - 4 * algebraMap Laurent (Cover parameter) parameter ∉ p.asIdeal ∨
      coord parameter .a ∉ p.asIdeal ∨ coord parameter .b ∉ p.asIdeal) :
    p ∈ Algebra.etaleLocus QuotientRing (Cover parameter) := by
  let π := algebraMap QuotientRing (Cover parameter)
  obtain ⟨i, hi⟩ := (quotient_principal_cover (PrimeSpectrum.comap π p)).mpr h
  have he := etale_localization (signSquare i) (anti i) (quotient_principal i)
  apply (Algebra.basicOpen_subset_etaleLocus_iff (f := π (signSquare i))).mpr _ hi
  exact he.1

/-- In particular all the previously constructed rational generic points
have finite étale degree-two fibres, even though they admit no rational lift. -/
theorem rational_fibre_double (n : ℕ) :
    letI := (rationalPoint n).toRingHom.toAlgebra
    WithBasis ℚ ((1 : ℚ) ⊗ₜ[QuotientRing] anti .time) ∧
      Module.finrank ℚ (ℚ ⊗[QuotientRing] Cover parameter) = 2 := by
  let := (rationalPoint n).toRingHom.toAlgebra
  have hq : IsUnit (algebraMap QuotientRing ℚ (signSquare .time)) := by
    change IsUnit (rationalPoint n (1 - 4 * sCoord))
    rw [map_sub, map_mul, map_one, map_ofNat, rationalPoint_s, isUnit_iff_ne_zero]
    have hp : (1 : ℚ) < 2 ^ (n + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
    linarith
  have h := quotient_baseChange .time ℚ hq
  exact ⟨h, h.finrank⟩

end Original

end Q478.Cone.QuotientModel
