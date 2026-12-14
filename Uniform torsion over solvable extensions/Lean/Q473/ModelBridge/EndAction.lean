import Q473.Variety.Points

/-! Galois conjugation on a faithful ring of endomorphisms of geometric points. -/
noncomputable section
namespace Q473.ModelBridge

open Q473.Variety

variable {K R : Type} [Field K] [Ring R] {A : AbelianVariety K}
    (act : R →+* AddMonoid.End A.Points) (hinj : Function.Injective act)
    (hstable : ∀ (σ : Field.absoluteGaloisGroup K) (r : R),
      ∃ s : R, ∀ x : A.Points, act s (σ • x) = σ • act r x)

private def conjugateEnd (σ : Field.absoluteGaloisGroup K) (r : R) : R :=
  (hstable σ r).choose

private theorem conjugateEnd_apply (σ : Field.absoluteGaloisGroup K) (r : R) (x : A.Points) :
    act (conjugateEnd act hstable σ r) (σ • x) = σ • act r x :=
  (hstable σ r).choose_spec x

include hinj

private theorem conjugateEnd_eq (σ : Field.absoluteGaloisGroup K) (r s : R)
    (h : ∀ x : A.Points, act s (σ • x) = σ • act r x) :
    conjugateEnd act hstable σ r = s := by
  apply hinj
  apply AddMonoidHom.ext
  intro x
  have he := (conjugateEnd_apply act hstable σ r (σ⁻¹ • x)).trans (h (σ⁻¹ • x)).symm
  rw [smul_inv_smul] at he
  exact he

private theorem conjugateEnd_one (r : R) : conjugateEnd act hstable 1 r = r := by
  apply conjugateEnd_eq act hinj hstable
  intro x
  simp only [one_smul]

private theorem conjugateEnd_mul (σ τ : Field.absoluteGaloisGroup K) (r : R) :
    conjugateEnd act hstable (σ * τ) r =
      conjugateEnd act hstable σ (conjugateEnd act hstable τ r) := by
  apply conjugateEnd_eq act hinj hstable
  intro x
  rw [mul_smul, conjugateEnd_apply, conjugateEnd_apply, mul_smul]

private def conjugateEndEquiv (σ : Field.absoluteGaloisGroup K) : R ≃+ R where
  toFun := conjugateEnd act hstable σ
  invFun := conjugateEnd act hstable σ⁻¹
  left_inv r := by
    rw [← conjugateEnd_mul act hinj hstable, inv_mul_cancel, conjugateEnd_one act hinj hstable]
  right_inv r := by
    rw [← conjugateEnd_mul act hinj hstable, mul_inv_cancel, conjugateEnd_one act hinj hstable]
  map_add' r s := by
    apply conjugateEnd_eq act hinj hstable
    intro x
    rw [map_add, map_add]
    change act (conjugateEnd act hstable σ r) (σ • x) +
      act (conjugateEnd act hstable σ s) (σ • x) = σ • (act r x + act s x)
    rw [conjugateEnd_apply, conjugateEnd_apply, smul_add]

/-- Conjugation by the actual Galois action on geometric points. -/
def endGalois : Field.absoluteGaloisGroup K →* (R ≃ₗ[ℤ] R) where
  toFun σ := (conjugateEndEquiv act hinj hstable σ).toIntLinearEquiv
  map_one' := LinearEquiv.ext (conjugateEnd_one act hinj hstable)
  map_mul' σ τ := LinearEquiv.ext (conjugateEnd_mul act hinj hstable σ τ)

theorem endGalois_apply (σ : Field.absoluteGaloisGroup K) (r : R) (x : A.Points) :
    act (endGalois act hinj hstable σ r) (σ • x) = σ • act r x :=
  conjugateEnd_apply act hstable σ r x

theorem endGalois_fixed_iff (σ : Field.absoluteGaloisGroup K) (r : R) :
    endGalois act hinj hstable σ r = r ↔ ∀ x : A.Points, act r (σ • x) = σ • act r x := by
  refine ⟨fun h x => ?_, conjugateEnd_eq act hinj hstable σ r r⟩
  simpa only [h] using endGalois_apply act hinj hstable σ r x

/-- It suffices to intersect the fields of definition conditions for a
finite generating family of the additive lattice. -/
theorem endGalois_ker_isOpen [Module.Finite ℤ R]
    (hdef : ∀ r : R, ∃ U : OpenSubgroup (Field.absoluteGaloisGroup K),
      ∀ σ ∈ U, ∀ x : A.Points, act r (σ • x) = σ • act r x) :
    IsOpen (↑(endGalois act hinj hstable).ker : Set (Field.absoluteGaloisGroup K)) := by
  obtain ⟨n, r, hr⟩ := Module.Finite.exists_fin (R := ℤ) (M := R)
  choose U hU using hdef
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have hopen : IsOpen (⋂ i : Fin n, (U (r i) : Set (Field.absoluteGaloisGroup K))) :=
    isOpen_iInter_of_finite fun i => (U (r i)).isOpen
  refine Filter.mem_of_superset (hopen.mem_nhds (Set.mem_iInter.mpr fun i => (U (r i)).one_mem)) ?_
  intro σ hσ
  change endGalois act hinj hstable σ = 1
  apply LinearEquiv.ext
  intro y
  change endGalois act hinj hstable σ y = y
  have hy : y ∈ Submodule.span ℤ (Set.range r) := by rw [hr]; exact Submodule.mem_top
  induction hy using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    exact (endGalois_fixed_iff act hinj hstable σ (r i)).mpr
      (hU (r i) σ (Set.mem_iInter.mp hσ i))
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul c a _ ha => rw [map_smul, ha]

end Q473.ModelBridge
