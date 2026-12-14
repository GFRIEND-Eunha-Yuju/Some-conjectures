import Q473.HeightBridge.ChartCover

/-! Passage of a basis of differentials from a domain to its field of fractions. -/

open Module

namespace Q473.Height

variable {S I : Type*} [CommRing S] [IsDomain S] [Algebra ℚ S]
    (F : Type*) [Field F] [CharZero F] [Algebra S F] [IsFractionRing S F]

/-- The localization map on differentials carries any basis to a basis. -/
noncomputable def genericDifferentialBasis (b : Basis I S Ω[S⁄ℚ]) : Basis I F Ω[F⁄ℚ] :=
  b.ofIsLocalizedModule F (nonZeroDivisors S) (KaehlerDifferential.map ℚ ℚ S F)

@[simp] theorem genericDifferentialBasis_apply (b : Basis I S Ω[S⁄ℚ]) (i : I) :
    genericDifferentialBasis F b i = KaehlerDifferential.map ℚ ℚ S F (b i) :=
  by simp only [genericDifferentialBasis, Basis.ofIsLocalizedModule_apply]

theorem generic_dlog_basis (f : I → Sˣ) (b : Basis I S Ω[S⁄ℚ])
    (hb : ∀ i, b i = (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S)) :
    (∀ i, algebraMap S F (f i : S) ≠ 0) ∧
    ∃ B : Basis I F Ω[F⁄ℚ], ∀ i, B i = (algebraMap S F (f i : S))⁻¹ •
      KaehlerDifferential.D ℚ F (algebraMap S F (f i : S)) := by
  refine ⟨fun i => ((f i).isUnit.map (algebraMap S F)).ne_zero,
    genericDifferentialBasis F b, fun i => ?_⟩
  have h : algebraMap S F (↑((f i)⁻¹) : S) = (algebraMap S F (f i : S))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, Units.inv_mul, map_one]
  rw [genericDifferentialBasis_apply, hb, map_smul, KaehlerDifferential.map_D,
    ← algebraMap_smul F, h]

/-- Multiply the basis vectors by the corresponding units before
localization. The resulting basis consists of ordinary derivatives. -/
theorem generic_derivative_basis (f : I → Sˣ) (b : Basis I S Ω[S⁄ℚ])
    (hb : ∀ i, b i = (↑((f i)⁻¹) : S) • KaehlerDifferential.D ℚ S (f i : S)) (i : I) :
    KaehlerDifferential.D ℚ F (algebraMap S F (f i : S)) =
      genericDifferentialBasis F (b.unitsSMul f) i := by
  rw [genericDifferentialBasis_apply, Basis.unitsSMul_apply, Units.smul_def,
    hb, smul_smul, Units.mul_inv, one_smul, KaehlerDifferential.map_D]

section

variable (S : Type*) [CommRing S] [IsDomain S] [Algebra ℚ S] [IsLocalRing S]
    [Algebra.FormallySmooth ℚ S] [Algebra.EssFiniteType ℚ S]
    (F : Type*) [Field F] [CharZero F] [Algebra S F] [IsFractionRing S F]

/-- The common index set is determined by the function field. -/
theorem exists_generic_coordinate_basis :
    ∃ (f : Fin (finrank F Ω[F⁄ℚ]) → Sˣ) (b : Basis (Fin (finrank F Ω[F⁄ℚ])) F Ω[F⁄ℚ]),
      ∀ i, KaehlerDifferential.D ℚ F (algebraMap S F (f i : S)) = b i := by
  obtain ⟨κ, hκ, f, b, hb⟩ := exists_essentially_smooth_dlog_basis S
  let _ := Fintype.ofFinite κ
  let B := genericDifferentialBasis F (b.unitsSMul f)
  let e := Fintype.equivFinOfCardEq (finrank_eq_card_basis B).symm
  refine ⟨fun i => f (e.symm i), B.reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply]
  exact generic_derivative_basis F f b hb _

end

/-- Form the index with the rational algebra of the field. This fixes
the instance before any algebra structures on the stalks are introduced. -/
abbrev absoluteFrameIndex (K : Type*) [Field K] [CharZero K] :=
  Fin (finrank K Ω[K⁄ℚ])

open AlgebraicGeometry

/-- For an integral quasi-compact scheme with essentially smooth stalks,
the finite frame atlas requires no independent choice of generic frames. -/
theorem finiteFrameAtlas_of_essentially_smooth (Y : Scheme) [IsIntegral Y] [CompactSpace Y]
    [CharZero Y.functionField] [∀ x : Y, Algebra ℚ (Y.presheaf.stalk x)]
    [∀ x : Y, Algebra.FormallySmooth ℚ (Y.presheaf.stalk x)]
    [∀ x : Y, Algebra.EssFiniteType ℚ (Y.presheaf.stalk x)] :
    Nonempty (FiniteFrameAtlas (absoluteFrameIndex Y.functionField) (schemeGermMap Y)) := by
  choose f b hb using fun x : Y =>
    exists_generic_coordinate_basis (Y.presheaf.stalk x) Y.functionField
  exact finiteFrameAtlas_of_scheme Y (fun x i => (f x i : Y.presheaf.stalk x)) b hb

end Q473.Height
