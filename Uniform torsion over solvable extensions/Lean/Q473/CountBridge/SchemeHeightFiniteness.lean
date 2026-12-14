import Q473.CountBridge.SchemeHeightGrowth

/-!
# From logarithmic chart coefficients to regular pluricanonical forms

The pointwise regularity condition is the last clause of CanonicalGrowthData.
Finiteness for regular pluricanonical forms on the proper model is kept
separate from the atlas comparison.
-/

open AlgebraicGeometry Module Q473.Height
namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [NumberField k] {n : ℕ}
    {X : Scheme.{0}} [IsIntegral X] [Algebra k X.functionField]

def RegularPluricanonical
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    (m : ℕ) (s : X.functionField) : Prop :=
  ∀ p : X, ∃ (r : X.presheaf.stalk p) (g : Fin (n+1) → X.presheaf.stalk p),
    s = algebraMap (X.presheaf.stalk p) X.functionField r *
      (b.det (fun i => KaehlerDifferential.D k X.functionField
        (algebraMap (X.presheaf.stalk p) X.functionField (g i)))) ^ m

def PluricanonicalFinite
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k]) : Prop :=
  ∀ (m : ℕ) (W : Submodule k X.functionField),
    (∀ s ∈ W, RegularPluricanonical (X := X) b m s) → FiniteDimensional k ↥W

theorem determinant_of_dlog {F : Type} [Field F] [CharZero F] [Algebra k F]
    (b : Basis (Fin (n+1)) F Ω[F⁄k]) (f : Fin (n+1) → F) :
    (b.map (absoluteDifferentials k F)).det
      (fun i => (f i)⁻¹ • KaehlerDifferential.D ℚ F (f i)) =
    (∏ i, (f i)⁻¹) * b.det (fun i => KaehlerDifferential.D k F (f i)) := by
  have hd := det_on_mapped_basis b (absoluteDifferentials k F)
    (fun i => KaehlerDifferential.D k F (f i))
  simp only [absoluteDifferentials_D] at hd
  have hs := (b.map (absoluteDifferentials k F)).det.toMultilinearMap.map_smul_univ
    (fun i => (f i)⁻¹) (fun i => KaehlerDifferential.D ℚ F (f i))
  rw [← hd, ← smul_eq_mul]
  exact hs

variable [CharZero X.functionField] {A : Type*}
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    (L : LineAtlas k X.functionField A) (opens : A → Set X)
    (hchart : ∀ a z, z ∈ L.chart a → ∀ x ∈ opens a, z ∈ ChartRings.stalkRing X x)
    (cover : ∀ x : X, ∃ a, x ∈ opens a)
    (f : A → Fin (n+1) → X.functionField)
    (units : ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a)
    (determinant : ∀ a, L.J a = (b.map (absoluteDifferentials k X.functionField)).det
      (fun i => (f a i)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a i)))

include opens hchart cover f units determinant

/-- Multiply the local coefficient by the m-th power of the product of
the inverse units to pass from logarithmic to ordinary differentials. -/
theorem LineAtlasRegular (m : ℕ) (s : X.functionField) (hs : s ∈ L.V m) :
    RegularPluricanonical (X := X) b m s := by
  intro p
  obtain ⟨a, ha⟩ := cover p
  have germ (z : X.functionField) (hz : z ∈ L.chart a) :
      ∃ r : X.presheaf.stalk p, algebraMap (X.presheaf.stalk p) X.functionField r = z :=
    hchart a z hz p ha
  obtain ⟨r, hr⟩ := germ (s / L.J a ^ m) (hs a)
  choose g hg using fun i => germ (f a i) (units a i).1
  choose u hu using fun i => germ ((f a i)⁻¹) (units a i).2
  have hJ := (determinant a).trans (determinant_of_dlog b (f a))
  refine ⟨r * (∏ i, u i) ^ m, g, ?_⟩
  rw [map_mul, map_pow, map_prod, hr]
  simp only [hu, hg]
  rw [mul_assoc, ← mul_pow, ← hJ, div_mul_cancel₀ _ (pow_ne_zero m (L.J_ne a))]

theorem LineAtlasFinite (finite : PluricanonicalFinite (X := X) b) :
    ∀ m, FiniteDimensional k ↥(L.V m) :=
  fun m => finite m (L.V m) (LineAtlasRegular (X := X) b L opens hchart cover f units determinant m)

end Q473.CountBridge
