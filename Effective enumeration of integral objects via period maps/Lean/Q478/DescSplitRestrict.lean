import Mathlib.FieldTheory.IntermediateField.Basic

/-! A geometric algebra point descends to an intermediate field exactly
when all its values belong to that field. -/
namespace Q478.Desc

variable {K Ω A : Type*} [Field K] [Field Ω] [Algebra K Ω]
  [CommRing A] [Algebra K A]

theorem restrictPoint_iff (M : IntermediateField K Ω) (x : A →ₐ[K] Ω) :
    (∀ a, x a ∈ M) ↔ ∃ y : A →ₐ[K] M, M.val.comp y = x := by
  constructor
  · intro h
    exact ⟨x.codRestrict M.toSubalgebra h, by ext a; rfl⟩
  · rintro ⟨y, rfl⟩ a
    exact (y a).property

theorem restrictPoint_unique (M : IntermediateField K Ω) (x : A →ₐ[K] Ω)
    {y z : A →ₐ[K] M} (hy : M.val.comp y = x) (hz : M.val.comp z = x) :
    y = z := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  exact DFunLike.congr_fun (hy.trans hz.symm) a

theorem restrictPoint_existsUnique_iff (M : IntermediateField K Ω) (x : A →ₐ[K] Ω) :
    (∀ a, x a ∈ M) ↔ ∃! y : A →ₐ[K] M, M.val.comp y = x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (restrictPoint_iff M x).mp h
    exact ⟨y, hy, fun _ hz => restrictPoint_unique M x hz hy⟩
  · rintro ⟨y, hy, _⟩
    exact (restrictPoint_iff M x).mpr ⟨y, hy⟩

end Q478.Desc
