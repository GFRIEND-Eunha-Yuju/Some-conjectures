import Q473.HeightBridge.Arithmetic

/-!
# Invariance of the two-coordinate normalized height

The finite product for integral coordinates is the reciprocal of the
absolute norm of their ideal. Its base change follows from the norm of
an extended ideal. The infinite product is reindexed by complex embeddings.
Each embedding of the smaller number field has exactly the relative degree
many extensions. Clearing the two denominators finishes the comparison.
-/

noncomputable section
open NumberField Module
open scoped Classical

namespace Q473.Height

namespace HeightExtension

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem over_places (x : Option Unit → K) :
    (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) =
      ∏ φ : K →+* ℂ, ⨆ i, ‖φ (x i)‖ := by
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => ⨆ i, ‖φ (x i)‖)]
  refine Finset.prod_congr rfl fun w _ => ?_
  have h (φ : K →+* ℂ) (hφ : φ ∈ ({φ | InfinitePlace.mk φ = w} : Finset _)) :
      (⨆ i, ‖φ (x i)‖) = ⨆ i, w (x i) := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, InfinitePlace.card_filter_mk_eq]

variable [Algebra K L]

private theorem card_extensions (L : Type) [Field L] [NumberField L] [Algebra K L]
    (ψ : K →+* ℂ) :
    ({φ : L →+* ℂ | φ.comp (algebraMap K L) = ψ} : Finset _).card = finrank K L := by
  let : Algebra K ℂ := ψ.toAlgebra
  rw [← AlgHom.card K L ℂ, Fintype.card]
  apply (Finset.card_nbij AlgHom.toRingHom ?_ AlgHom.toRingHom_injective.injOn ?_).symm
  · intro σ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact RingHom.ext fun x => σ.commutes x
  · intro φ hφ
    have he : φ.comp (algebraMap K L) = ψ := (Finset.mem_filter.mp hφ).2
    exact ⟨⟨φ, fun x => DFunLike.congr_fun he x⟩, Finset.mem_univ _, rfl⟩

private theorem infinite_product (L : Type) [Field L] [NumberField L] [Algebra K L]
    (x : Option Unit → K) :
    (∏ w : InfinitePlace L, (⨆ i, w (algebraMap K L (x i))) ^ w.mult) =
      (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ w.mult) ^ finrank K L := by
  rw [over_places (fun i => algebraMap K L (x i)), over_places x,
    ← Finset.prod_fiberwise Finset.univ (fun φ : L →+* ℂ => φ.comp (algebraMap K L))
      (fun φ => ⨆ i, ‖φ (algebraMap K L (x i))‖), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  have h (φ : L →+* ℂ)
      (hφ : φ ∈ ({φ | φ.comp (algebraMap K L) = ψ} : Finset _)) :
      (⨆ i, ‖φ (algebraMap K L (x i))‖) = ⨆ i, ‖ψ (x i)‖ := by
    rw [← (Finset.mem_filter.mp hφ).2]
    rfl
  rw [Finset.prod_congr rfl h, Finset.prod_const, card_extensions L ψ]

private theorem finite_product (L : Type) [Field L] [NumberField L] [Algebra K L]
    (x : Option Unit → 𝓞 K) (hx : x ≠ 0) :
    (∏ᶠ w : FinitePlace L, ⨆ i, w (algebraMap K L (x i))) =
      (∏ᶠ w : FinitePlace K, ⨆ i, w (x i)) ^ finrank K L := by
  let y := fun i => algebraMap (𝓞 K) (𝓞 L) (x i)
  have hy : y ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    refine Function.ne_iff.mpr ⟨i, ?_⟩
    change algebraMap (𝓞 K) (𝓞 L) (x i) ≠ 0
    exact map_ne_zero_of_mem_nonZeroDivisors (algebraMap (𝓞 K) (𝓞 L))
      (FaithfulSMul.algebraMap_injective _ _) (mem_nonZeroDivisors_iff_ne_zero.mpr hi)
  have hr : finrank (𝓞 K) (𝓞 L) = finrank K L := by
    rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L]
  have hn : Ideal.absNorm (Ideal.span (Set.range y)) =
      Ideal.absNorm (Ideal.span (Set.range x)) ^ finrank K L := by
    change Ideal.absNorm (Ideal.span (Set.range (algebraMap (𝓞 K) (𝓞 L) ∘ x))) = _
    rw [Set.range_comp, ← Ideal.map_span, Ideal.absNorm_algebraMap, hr]
  have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  rw [hn, Nat.cast_pow] at h
  have h' := congrArg (fun r : ℝ => r ^ finrank K L)
    (NumberField.absNorm_mul_finprod_finitePlace_eq_one hx)
  rw [mul_pow, one_pow] at h'
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h) (h.trans h'.symm)

private theorem integral_height (L : Type) [Field L] [NumberField L] [Algebra K L]
    (x : Option Unit → 𝓞 K) :
    _root_.Height.mulHeight (fun i => algebraMap K L (x i)) =
      _root_.Height.mulHeight (fun i => (x i : K)) ^ finrank K L := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have h : (x i : K) ≠ 0 := by exact_mod_cast hi
  have hK : (fun j => (x j : K)) ≠ 0 := Function.ne_iff.mpr ⟨i, h⟩
  have hL : (fun j => algebraMap K L (x j)) ≠ 0 :=
    Function.ne_iff.mpr ⟨i, (map_ne_zero (algebraMap K L)).mpr h⟩
  rw [NumberField.mulHeight_eq hL, NumberField.mulHeight_eq hK, mul_pow,
    infinite_product L (fun j => (x j : K)), finite_product L x hx]

private theorem clear_pair (x : Option Unit → K) :
    ∃ c : K, c ≠ 0 ∧ ∃ y : Option Unit → 𝓞 K, ∀ i, (y i : K) = c * x i := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 K) (x none)
  obtain ⟨c, d, hd, h'⟩ := IsFractionRing.div_surjective (𝓞 K) (x (some ()))
  have hb' : (b : K) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hb
  have hd' : (d : K) ≠ 0 := by exact_mod_cast mem_nonZeroDivisors_iff_ne_zero.mp hd
  change (a : K) / b = x none at h
  change (c : K) / d = x (some ()) at h'
  refine ⟨(b : K) * d, mul_ne_zero hb' hd',
    fun i => Option.elim i (a * d) (fun _ => c * b), ?_⟩
  rintro (_ | ⟨⟩)
  · change (a : K) * d = _
    rw [← h]
    field_simp <;> ring
  · change (c : K) * b = _
    rw [← h']
    field_simp <;> ring

theorem normalized_logHeight (L : Type) [Field L] [NumberField L] [Algebra K L]
    (x : Option Unit → K) :
    _root_.Height.logHeight (fun i => algebraMap K L (x i)) / finrank ℚ L =
      _root_.Height.logHeight x / finrank ℚ K := by
  obtain ⟨c, hc, y, hy⟩ := clear_pair x
  have he : (fun i => (y i : K)) = c • x := funext hy
  have he' : (fun i => algebraMap K L (y i)) =
      algebraMap K L c • (fun i => algebraMap K L (x i)) := by
    funext i
    rw [hy, map_mul]
    rfl
  have h := integral_height L y
  rw [he', he, _root_.Height.mulHeight_smul_eq_mulHeight _ ((map_ne_zero (algebraMap K L)).mpr hc),
    _root_.Height.mulHeight_smul_eq_mulHeight _ hc] at h
  rw [_root_.Height.logHeight_eq_log_mulHeight, h, Real.log_pow,
    _root_.Height.logHeight_eq_log_mulHeight, ← Module.finrank_mul_finrank ℚ K L, Nat.cast_mul]
  have hKL : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  rw [mul_comm (finrank ℚ K : ℝ), mul_div_mul_left _ _ hKL]

end HeightExtension

theorem generated (K : Type) [Field K] [NumberField K] (x : Option Unit → K)
    (hx : (Set.range x).Finite) :
    FieldPlaces.generatedHeight x = _root_.Height.logHeight x / Module.finrank ℚ K := by
  let F := IntermediateField.adjoin ℚ (Set.range x)
  let : NumberField F := {}
  let y : Option Unit → F := fun i => ⟨x i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  unfold FieldPlaces.generatedHeight
  dsimp only
  rw [dite_eq_left (show (Set.range x).Finite ∧ NumberField F from ⟨hx, inferInstance⟩)]
  exact (HeightExtension.normalized_logHeight K y).symm

end Q473.Height
