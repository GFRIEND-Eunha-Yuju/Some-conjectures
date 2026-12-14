import Mathlib

/-!
# Degrees of iterated function field embeddings

For every intermediate field F the tower φ(F) ≤ φ(E) ≤ E compares
the index of φ(F) in E with that of F in E. All statements use
finrank, with the usual value zero for infinite degree.
-/

namespace Q476.GeomIterateRank

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Transport the lower step of the tower by the original embedding. -/
theorem finrank_map (φ : E →ₐ[K] E) (F : IntermediateField K E) :
    Module.finrank (F.map φ) E = Module.finrank F E * Module.finrank φ.fieldRange E := by
  have h : F.map φ ≤ φ.fieldRange := by
    rintro _ ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  letI : Algebra (F.map φ) φ.fieldRange :=
    (IntermediateField.inclusion h).toRingHom.toAlgebra
  letI : IsScalarTower (F.map φ) φ.fieldRange E :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have heq : Module.finrank F E = Module.finrank (F.map φ) φ.fieldRange :=
    Algebra.finrank_eq_of_equiv_equiv (F.equivMap φ).toRingEquiv
      φ.equivFieldRange.toRingEquiv (by ext x; rfl)
  rw [heq, Module.finrank_mul_finrank]

theorem fieldRange_comp (φ ψ : E →ₐ[K] E) :
    (φ.comp ψ).fieldRange = ψ.fieldRange.map φ := by
  apply SetLike.ext
  intro y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨ψ x, ⟨x, rfl⟩, rfl⟩
  · rintro ⟨z, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, rfl⟩

theorem finrank_comp (φ ψ : E →ₐ[K] E) :
    Module.finrank (φ.comp ψ).fieldRange E =
      Module.finrank ψ.fieldRange E * Module.finrank φ.fieldRange E := by
  rw [fieldRange_comp, finrank_map]

theorem finrank_one :
    Module.finrank (1 : E →ₐ[K] E).fieldRange E = 1 := by
  apply Module.finrank_of_bijective_algebraMap
  exact ⟨fun _ _ h => Subtype.ext h, fun x => ⟨⟨x, ⟨x, rfl⟩⟩, rfl⟩⟩

theorem finrank_pow (φ : E →ₐ[K] E) {δ : ℕ}
    (h : Module.finrank φ.fieldRange E = δ) (k : ℕ) :
    Module.finrank (φ ^ k).fieldRange E = δ ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, finrank_one]
  | succ k ih =>
    rw [pow_succ' φ, pow_succ δ]
    change Module.finrank (φ.comp (φ ^ k)).fieldRange E = _
    rw [finrank_comp, ih, h]

theorem finrank_comp_self (φ : E →ₐ[K] E) {δ : ℕ}
    (h : Module.finrank φ.fieldRange E = δ) :
    Module.finrank (φ.comp φ).fieldRange E = δ ^ 2 := by
  rw [finrank_comp, h, pow_two]

end Q476.GeomIterateRank
