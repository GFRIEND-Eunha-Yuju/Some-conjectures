import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Simultaneous splitting of finitely many closed points over a number field

Use the absolute normal closures of their residue fields inside ℂ. In a pullback,
the two images generate the residue field. Splitting forces the first image into
the second, for every point of the pullback over the specified set.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory IntermediateField Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Positive.Whole.Split52

/-- A closed point is finite over the base field, even when the structure map
is only locally of finite type and the ambient scheme is not separated. -/
private theorem residue_numberField {K : Type} [Field K] [NumberField K]
    {R : Scheme.{0}} (π : R ⟶ Sp K) [LocallyOfFiniteType π] (x : R) (hx : IsClosed {x}) :
    NumberField (R.residueField x) := by
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  let r := (π.pt (R.ptRes x)).toRingHom
  have hf : IsFinite (Sp.map r) := by
    change IsFinite (Sp.pt (π.pt (R.ptRes x)).toRingHom).hom
    rw [Sp.pt_toRingHom]
    change IsFinite (R.fromSpecResidueField x ≫ π)
    exact isFinite_iff_locallyOfFiniteType_of_jacobsonSpace.mpr inferInstance
  let := r.toAlgebra
  have : Module.Finite K (R.residueField x) :=
    (IsFinite.SpecMap_iff (CommRingCat.ofHom r)).mp hf
  exact NumberField.of_module_finite K _

/-- An arbitrary copy of `k` inside `L` lies in every copy of its normal closure.
There are no compatibility assumptions on the two embeddings. -/
private theorem range_le_normal {k L : Type} [Field k] [NumberField k] [Field L]
    (f : k →+* L) (g : normalClosure ℚ k ℂ →+* L) :
    f.fieldRange ≤ g.fieldRange := by
  let E := normalClosure ℚ k ℂ
  have : IsNormalClosure ℚ k E :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ ↦ IsAlgClosed.splits _)
  have eq : g.comp (algebraMap ℚ E) = f.comp (algebraMap ℚ k) := Subsingleton.elim ..
  rintro _ ⟨x, rfl⟩
  have hs : ((minpoly ℚ x).map (algebraMap ℚ E)).Splits := IsNormalClosure.splits x
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  change f x ∈ g.range
  apply hs.mem_range_of_isRoot ((minpoly.monic hx).map _).ne_zero
  rw [Polynomial.IsRoot.def, Polynomial.map_map, eq, ← Polynomial.map_map,
    Polynomial.eval_map_apply, Polynomial.eval_map_algebraMap, minpoly.aeval, map_zero]

/-- Split all points of `T` at once. The same number field works for every
choice of pullback, and `y` is not required to be closed. -/
theorem exists_split {K : IntermediateField ℚ ℂ} [NumberField K] {R : Scheme.{0}}
    (π : R ⟶ Sp K) [LocallyOfFiniteType π] (T : Set R) (hT : T.Finite)
    (hc : ∀ x ∈ T, IsClosed {x}) :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F) (h : K ≤ F),
      ∀ {R' : Scheme.{0}} (u : R' ⟶ R) (ρ : R' ⟶ Sp F),
        IsPullback u ρ π (Sp.map (IntermediateField.inclusion h).toRingHom) →
        ∀ y : R', u y ∈ T → Function.Surjective (ρ.mapRes y) := by
  have := hT.to_subtype
  have num (x : T) : NumberField (R.residueField x.val) :=
    residue_numberField π _ (hc _ x.property)
  let E (x : T) := normalClosure ℚ (R.residueField x.val) ℂ
  let F := K ⊔ ⨆ x : T, E x
  have fd (x : T) : FiniteDimensional ℚ (E x) :=
    normalClosure.is_finiteDimensional _ _ _
  have fin : FiniteDimensional ℚ F := finiteDimensional_sup _ _
  refine ⟨F, NumberField.mk, le_sup_left, ?_⟩
  intro R' u ρ sq y hy
  let x : T := ⟨u y, hy⟩
  have : NumberField (R.residueField (u y)) := num x
  have hE : E x ≤ F := (le_iSup E x).trans le_sup_right
  let g := ((Sp F).ptRes (ρ y)).toRingHom.comp (IntermediateField.inclusion hE).toRingHom
  have inc : (u.mapRes y).fieldRange ≤ (ρ.mapRes y).fieldRange := by
    refine (range_le_normal (u.mapRes y) ((ρ.mapRes y).comp g)).trans ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨g z, rfl⟩
  exact RingHom.fieldRange_eq_top_iff.mp
    ((sup_eq_right.mpr inc).symm.trans (Scheme.pt.sup_fieldRange_mapRes sq y))

#print axioms exists_split
end Positive.Whole.Split52
