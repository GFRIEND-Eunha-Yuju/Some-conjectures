import Q473.HeightBridge.Arithmetic

/-!
# Number field places with absolute height normalization

Adapted from OAI commit `0a7d702ba75db81ba09de7600adeefcd637588c1`,
Transcendence/Arith/Place/{Defs,Value,Product}.lean. We use a disjoint
sum of Mathlib's infinite places and height-one primes.
-/

noncomputable section

open NumberField IsDedekindDomain Filter
open scoped Classical

namespace Q473.Height

namespace CanonicalFinite

variable {k : Type} [Field k] [NumberField k] (v : HeightOneSpectrum (𝓞 k))

def prime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

def degree : ℕ := v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ

theorem degree_pos : 0 < degree v := by
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

def place : FinitePlace k := FinitePlace.equivHeightOneSpectrum.symm v

theorem nonarchimedean :
    IsNonarchimedean (fun x => (place v).val x ^ (degree v : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp ((place v).add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow ((place v).val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow ((place v).val.nonneg _) h (by positivity))

def abv : AbsoluteValue k ℝ where
  toFun x := (place v).val x ^ (degree v : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (degree v : ℝ)⁻¹) (map_mul (place v).val x y)).trans
      (Real.mul_rpow ((place v).val.nonneg x) ((place v).val.nonneg y))
  nonneg' x := Real.rpow_nonneg ((place v).val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg ((place v).val.nonneg x)).trans
      ⟨fun h => (place v).val.eq_zero.mp h.1,
        fun h => ⟨(place v).val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr
          (degree_pos v).ne')⟩⟩
  add_le' _ _ := (nonarchimedean v).add_le
    (fun x => Real.rpow_nonneg ((place v).val.nonneg x) _)

theorem abv_pow_degree (x : k) : abv v x ^ degree v = place v x :=
  Real.rpow_inv_natCast_pow ((place v).val.nonneg _) (degree_pos v).ne'

end CanonicalFinite

variable (k : Type) [Field k] [NumberField k]

def canonicalPlaces : FieldPlaces k where
  Place := InfinitePlace k ⊕ HeightOneSpectrum (𝓞 k)
  abv := Sum.elim (fun w => w.val) CanonicalFinite.abv
  degree := Sum.elim (fun w => w.mult) CanonicalFinite.degree
  finiteData := Sum.elim (fun _ => none)
    (fun v => some (CanonicalFinite.prime v, v.asIdeal.ramificationIdx ℤ))
  normalizedLogDiscriminant := Real.log |NumberField.discr k| / Module.finrank ℚ k

private theorem eventually_finite_place {P : (canonicalPlaces k).Place → Prop}
    (h : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, P (Sum.inr v)) :
    ∀ᶠ v in cofinite, P v := by
  rw [eventually_cofinite] at h ⊢
  let i : InfinitePlace k → (canonicalPlaces k).Place := Sum.inl
  let j : HeightOneSpectrum (𝓞 k) → (canonicalPlaces k).Place := Sum.inr
  apply ((Set.finite_range i).union (h.image j)).subset
  rintro (w | v) hv
  · exact Or.inl ⟨w, rfl⟩
  · exact Or.inr ⟨v, hv, rfl⟩

theorem canonicalPlaces_nonarchimedean :
    ∀ᶠ v in cofinite, ∀ x y : k, (canonicalPlaces k).abv v (x+y) ≤
      max ((canonicalPlaces k).abv v x) ((canonicalPlaces k).abv v y) := by
  apply eventually_finite_place k
  exact Eventually.of_forall fun v => CanonicalFinite.nonarchimedean v

theorem canonicalPlaces_unit (x : k) (hx : x ≠ 0) :
    ∀ᶠ v in cofinite, (canonicalPlaces k).abv v x = 1 := by
  apply eventually_finite_place k
  have h : ∀ᶠ v : HeightOneSpectrum (𝓞 k) in cofinite, CanonicalFinite.place v x = 1 := by
    rw [eventually_cofinite]
    exact ((FinitePlace.hasFiniteMulSupport hx : {w : FinitePlace k | w x ≠ 1}.Finite).preimage
      FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)
  filter_upwards [h] with v hv
  apply (pow_left_inj₀ ((CanonicalFinite.abv v).nonneg x) zero_le_one
    (CanonicalFinite.degree_pos v).ne').mp
  rwa [CanonicalFinite.abv_pow_degree, one_pow]

private theorem split_prod {f : (canonicalPlaces k).Place → ℝ}
    (hf : Function.HasFiniteMulSupport f) :
    (∏ᶠ v, f v) = (∏ w : InfinitePlace k, f (Sum.inl w)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 k), f (Sum.inr v) := by
  let i : InfinitePlace k → (canonicalPlaces k).Place := Sum.inl
  let j : HeightOneSpectrum (𝓞 k) → (canonicalPlaces k).Place := Sum.inr
  have hi : Function.Injective i := fun _ _ h => Sum.inl.inj h
  have hj : Function.Injective j := fun _ _ h => Sum.inr.inj h
  have cover : Set.range i ∪ Set.range j = Set.univ := by
    apply Set.eq_univ_of_forall
    rintro (w | v)
    · exact Or.inl ⟨w, rfl⟩
    · exact Or.inr ⟨v, rfl⟩
  have disj : Disjoint (Set.range i) (Set.range j) := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, rfl⟩ ⟨v, hv⟩
    cases hv
  rw [← finprod_mem_univ f, ← cover, finprod_mem_union' disj (hf.inter_of_right _)
    (hf.inter_of_right _), finprod_mem_range hi, finprod_mem_range hj,
    finprod_eq_prod_of_fintype]

private theorem canonicalPlaces_prod (x : k) (hx : x ≠ 0) :
    ∏ᶠ v, (canonicalPlaces k).abv v x ^ (canonicalPlaces k).degree v = 1 := by
  let f := fun v => (canonicalPlaces k).abv v x ^ (canonicalPlaces k).degree v
  have hf : Function.HasFiniteMulSupport f := by
    apply (eventually_cofinite (p := fun v => f v = 1)).mp
    filter_upwards [canonicalPlaces_unit k x hx] with v hv
    change (canonicalPlaces k).abv v x ^ (canonicalPlaces k).degree v = 1
    rw [hv, one_pow]
  have he : (∏ᶠ v : HeightOneSpectrum (𝓞 k), f (Sum.inr v)) =
      ∏ᶠ w : FinitePlace k, w x := by
    calc
      _ = ∏ᶠ v : HeightOneSpectrum (𝓞 k), CanonicalFinite.place v x :=
        finprod_congr (fun v => CanonicalFinite.abv_pow_degree v x)
      _ = _ := finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := fun v => v x)
  change (∏ᶠ v, f v) = 1
  rw [split_prod k hf, he]
  exact prod_abs_eq_one hx

theorem canonicalPlaces_product_formula (x : k) (hx : x ≠ 0) :
    ∑ᶠ v, (canonicalPlaces k).weight v * Real.log ((canonicalPlaces k).abv v x) = 0 := by
  have h := congrArg Real.log (canonicalPlaces_prod k x hx)
  rw [Real.log_one, Real.log_finprod
    (fun v => pow_pos (((canonicalPlaces k).abv v).pos hx) _)] at h
  calc
    _ = (∑ᶠ v, Real.log ((canonicalPlaces k).abv v x ^ (canonicalPlaces k).degree v)) *
        (Module.finrank ℚ k : ℝ)⁻¹ := by
          rw [finsum_mul]
          refine finsum_congr fun v => ?_
          rw [FieldPlaces.weight, Real.log_pow]
          ring
    _ = 0 := by rw [h, zero_mul]

private def canonicalMax (v : (canonicalPlaces k).Place) (x : Option Unit → k) : ℝ :=
  ⨆ i, (canonicalPlaces k).abv v (x i)

private theorem canonicalMax_ge (v : (canonicalPlaces k).Place) (x : Option Unit → k)
    (i : Option Unit) : (canonicalPlaces k).abv v (x i) ≤ canonicalMax k v x :=
  le_ciSup (Set.finite_range (fun j => (canonicalPlaces k).abv v (x j))).bddAbove i

private theorem canonicalMax_finite_pow (v : HeightOneSpectrum (𝓞 k)) (x : Option Unit → k) :
    canonicalMax k (Sum.inr v) x ^ CanonicalFinite.degree v =
      ⨆ i, CanonicalFinite.place v (x i) := by
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.exists_max_image _ (CanonicalFinite.abv v)
    (Set.finite_range x) (Set.range_nonempty x)
  have he : CanonicalFinite.abv v (x i) = canonicalMax k (Sum.inr v) x :=
    le_antisymm (canonicalMax_ge k _ x i) (ciSup_le fun j => hi _ ⟨j, rfl⟩)
  apply le_antisymm
  · rw [← he, CanonicalFinite.abv_pow_degree]
    exact le_ciSup (Set.finite_range (fun j => CanonicalFinite.place v (x j))).bddAbove i
  · apply ciSup_le
    intro j
    rw [← CanonicalFinite.abv_pow_degree]
    exact pow_le_pow_left₀ ((CanonicalFinite.abv v).nonneg _) (canonicalMax_ge k _ x j) _

private theorem canonicalMax_support (x : Option Unit → k) (hx : x ≠ 0) :
    Function.HasFiniteMulSupport
      (fun v => canonicalMax k v x ^ (canonicalPlaces k).degree v) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hu : ∀ᶠ v in cofinite, ∀ j, (canonicalPlaces k).abv v (x j) ≤ 1 := by
    apply eventually_all.mpr
    intro j
    by_cases hj : x j = 0
    · simp [hj]
    · exact (canonicalPlaces_unit k _ hj).mono fun _ hv => hv.le
  apply (eventually_cofinite (p := fun v =>
    canonicalMax k v x ^ (canonicalPlaces k).degree v = 1)).mp
  filter_upwards [hu, canonicalPlaces_unit k (x i) hi] with v hv he
  have h : canonicalMax k v x = 1 :=
    le_antisymm (ciSup_le hv) (he.ge.trans (canonicalMax_ge k v x i))
  rw [h, one_pow]

private theorem canonicalMax_mulHeight (x : Option Unit → k) (hx : x ≠ 0) :
    _root_.Height.mulHeight x = ∏ᶠ v, canonicalMax k v x ^ (canonicalPlaces k).degree v := by
  rw [split_prod k (canonicalMax_support k x hx), NumberField.mulHeight_eq hx]
  refine congrArg₂ _ rfl ?_
  refine Eq.trans (finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w => ⨆ i, w (x i))).symm ?_
  exact finprod_congr fun v => (canonicalMax_finite_pow k v x).symm

/-- Local height comparison for the two coordinates in the scalar height.
The zero pair is included, as in Arith/Place/Budget.lean. -/
theorem canonicalPlaces_localSum (x : Option Unit → k) (_hx : (Set.range x).Finite) :
    _root_.Height.logHeight x / Module.finrank ℚ k =
      ∑ᶠ v, (canonicalPlaces k).weight v * Real.log (⨆ i, (canonicalPlaces k).abv v (x i)) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hp (v : (canonicalPlaces k).Place) : 0 < canonicalMax k v x :=
    (((canonicalPlaces k).abv v).pos hi).trans_le (canonicalMax_ge k v x i)
  rw [_root_.Height.logHeight_eq_log_mulHeight, canonicalMax_mulHeight k x hx,
    Real.log_finprod (fun v => pow_pos (hp v) _), div_eq_mul_inv, finsum_mul]
  refine finsum_congr fun v => ?_
  rw [Real.log_pow, FieldPlaces.weight, canonicalMax]
  ring

end Q473.Height
