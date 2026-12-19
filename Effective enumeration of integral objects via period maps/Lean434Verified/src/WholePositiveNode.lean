import WholeKFinite
import WholePositiveModel

/-! # Positive dimension of nodes after extension of the ground field

A flat surjection lifts generalizations, and a closed surjection lifts specializations.
In either case one strict pair suffices, without any finiteness condition on the schemes.
-/

open AlgebraicGeometry CategoryTheory Bridge434.Cech

namespace Positive.Whole

universe w

variable {X Y : Scheme.{w}}

private theorem positive_iff_lt (X : Scheme.{w}) :
    0 < topologicalKrullDim X ↔ ∃ x y : X, x < y := by
  rw [topologicalKrullDim, Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X)),
    Order.krullDim_pos_iff]

/-- Lift the more special point by surjectivity, then its generalization by flatness. -/
theorem positive_of_flat_surjective (f : X ⟶ Y) [Flat f] [Surjective f]
    (hd : 0 < topologicalKrullDim Y) : 0 < topologicalKrullDim X := by
  obtain ⟨y, z, hyz⟩ := (positive_iff_lt Y).mp hd
  obtain ⟨x, rfl⟩ := f.surjective y
  obtain ⟨w, hxw, rfl⟩ := Flat.generalizingMap f (Scheme.le_iff_specializes.mp hyz.le)
  exact (positive_iff_lt X).mpr ⟨x, w, lt_of_le_not_ge hxw
    (fun h ↦ hyz.not_ge (f.continuous.specialization_monotone h))⟩

/-- A dominant universally closed morphism is surjective and lifts specializations. -/
theorem positive_of_dominant_universallyClosed (f : X ⟶ Y) [IsDominant f] [UniversallyClosed f]
    (hd : 0 < topologicalKrullDim Y) : 0 < topologicalKrullDim X := by
  have := Surjective.of_universallyClosed_of_isDominant f
  obtain ⟨y, z, hyz⟩ := (positive_iff_lt Y).mp hd
  obtain ⟨w, rfl⟩ := f.surjective z
  obtain ⟨x, hxw, rfl⟩ := f.isClosedMap.specializingMap (Scheme.le_iff_specializes.mp hyz.le)
  exact (positive_iff_lt X).mpr ⟨x, w, lt_of_le_not_ge hxw
    (fun h ↦ hyz.not_ge (f.continuous.specialization_monotone h))⟩

/-- In particular a dominant finite cover of a positive-dimensional node has positive dimension. -/
theorem positive_of_dominant_finite (f : X ⟶ Y) [IsDominant f] [IsFinite f]
    (hd : 0 < topologicalKrullDim Y) : 0 < topologicalKrullDim X :=
  positive_of_dominant_universallyClosed f hd

/-- For a Jacobson target even a dense image suffices in the compact, locally Noetherian case:
the discrete-source argument of `positive_model_of_dense` applies with both outer maps identities. -/
theorem positive_of_dominant_of_jacobson [JacobsonSpace Y] [IsLocallyNoetherian X] [CompactSpace X]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [IsDominant f]
    (hd : 0 < topologicalKrullDim Y) : 0 < topologicalKrullDim X :=
  positive_model_of_dense (𝟙 Y) f f.denseRange (𝟙 X) hd

/-- Ascent of positive dimension along an arbitrary field extension, on any pullback model. -/
theorem positive_field_pullback {K L : Type w} [Field K] [Field L]
    {u : X ⟶ Y} {πF : X ⟶ Sp L} {π : Y ⟶ Sp K} {i : K →+* L}
    (sq : IsPullback u πF π (Sp.map i))
    (hd : 0 < topologicalKrullDim Y) : 0 < topologicalKrullDim X := by
  obtain ⟨_, hsur, hflat⟩ := field_fpqc i
  have : Surjective u := MorphismProperty.of_isPullback (P := @Surjective) sq.flip hsur
  have : Flat u := MorphismProperty.of_isPullback (P := @Flat) sq.flip hflat
  exact positive_of_flat_surjective u hd

/-- For locally finite type nodes, combine ascent with descent from `WholeKFinite`. -/
theorem positive_field_pullback_iff {K L : Type} [Field K] [Field L] {Z ZF : Scheme.{0}}
    {u : ZF ⟶ Z} {πF : ZF ⟶ Sp L} {π : Z ⟶ Sp K} [LocallyOfFiniteType π] {i : K →+* L}
    (sq : IsPullback u πF π (Sp.map i)) :
    0 < topologicalKrullDim ZF ↔ 0 < topologicalKrullDim Z :=
  ⟨positive_of_field_pullback sq, positive_field_pullback sq⟩

/-- The exact base change used by a number-field node; neither field needs to be finite over ℚ. -/
theorem positive_number_field_pullback {K F : IntermediateField ℚ ℂ} {h : K ≤ F}
    {Z ZF : Scheme.{0}} {u : ZF ⟶ Z} {πF : ZF ⟶ Sp F} {π : Z ⟶ Sp K}
    (sq : IsPullback u πF π (Sp.map (IntermediateField.inclusion h).toRingHom))
    (hd : 0 < topologicalKrullDim Z) : 0 < topologicalKrullDim ZF :=
  positive_field_pullback sq hd

#print axioms positive_of_flat_surjective
#print axioms positive_of_dominant_universallyClosed
#print axioms positive_of_dominant_finite
#print axioms positive_of_dominant_of_jacobson
#print axioms positive_field_pullback
#print axioms positive_field_pullback_iff
#print axioms positive_number_field_pullback

end Positive.Whole
