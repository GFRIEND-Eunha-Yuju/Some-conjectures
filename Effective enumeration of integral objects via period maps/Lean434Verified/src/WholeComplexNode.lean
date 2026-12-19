import WholeComplexComparison
import WholeNormalExtension
import WholeModificationBase

/-! # Passing from ground-field nodes to their actual complex normalizations

The immersion in the absolute product follows from separatedness of the
base. We form the action and the smooth-locus normalization over ℂ. Their
comparison with the pulled-back modification uses perfectness, not finite
presentation or smoothness of the extension of fields.
-/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc

section Product
variable {S W X Y : Scheme.{0}} [S.IsSeparated]

/-- The comparison of a relative product with the absolute product is the
base change of the diagonal. -/
theorem node_product_closed (b : X ⟶ S) (p : Y ⟶ S) :
    IsClosedImmersion (prod.lift (pullback.fst b p) (pullback.snd b p)) := by
  have sq : IsPullback (pullback.fst b p ≫ b)
      (prod.lift (pullback.fst b p) (pullback.snd b p)) (prod.lift (𝟙 S) (𝟙 S))
      (prod.map b p) := by
    refine IsPullback.mk' ?_ ?_ ?_
    · apply prod.hom_ext <;> simp [pullback.condition]
    · intro T x y _ h
      apply pullback.hom_ext
      · simpa only [Category.assoc, prod.lift_fst] using congrArg (· ≫ prod.fst) h
      · simpa only [Category.assoc, prod.lift_snd] using congrArg (· ≫ prod.snd) h
    · intro T x y h
      have h₁ : x = y ≫ prod.fst ≫ b := by simpa using congrArg (· ≫ prod.fst) h
      have h₂ : x = y ≫ prod.snd ≫ p := by simpa using congrArg (· ≫ prod.snd) h
      have he : (y ≫ prod.fst) ≫ b = (y ≫ prod.snd) ≫ p := by
        rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
      refine ⟨pullback.lift _ _ he, ?_, ?_⟩
      · rw [pullback.lift_fst_assoc, Category.assoc, ← h₁]
      · apply prod.hom_ext <;> simp
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion) sq inferInstance

/-- The relative node condition in Definition 3.1 implies the closed
immersion needed for the complex atlas comparison. -/
theorem node_absolute_closed {b : X ⟶ S} {p : Y ⟶ S} {z : W ⟶ X} {a : W ⟶ Y}
    (e : z ≫ b = a ≫ p) [IsClosedImmersion (pullback.lift z a e)] :
    IsClosedImmersion (prod.lift z a) := by
  have := node_product_closed b p
  have h : prod.lift z a = pullback.lift z a e ≫
      prod.lift (pullback.fst b p) (pullback.snd b p) := by
    apply prod.hom_ext <;> simp
  rw [h]
  infer_instance
end Product

variable {S Z X : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} [NumberField K]
  {z : Z ⟶ Sp K} {a : Z ⟶ D.U} {A : AtlasAction D a z} {b : Sp K ⟶ S}
  {u : X ⟶ Z} {π : X ⟶ Sp ℂ} [GroupoidLaws D]

/-- The smooth-locus normalization of the complex fibre itself computes
`M.Complex`. Neither a comparison map nor its equivariance is a premise. -/
theorem NormalModification.complex_iff_fibre [LocallyOfFiniteType z] [LocallyOfFiniteType π]
    (M : NormalModification A) (sq : IsPullback u π z (Sp.map (algebraMap K ℂ)))
    (N : NormalModification (A.baseChange sq))
    (hm : M.O = z.smoothLocus) (hn : N.O = π.smoothLocus) :
    M.Complex ↔ ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O) := by
  have ho : u ⁻¹ᵁ M.O = N.O := by rw [hm,hn,smoothLocus_field_pullback sq]
  obtain ⟨v,sn,_⟩ := normalization_open_fieldExtension sq ho
  exact M.complex_iff_normalization N sq (A.baseChange_equivariant sq) ho sn

/-- Pass to actual positive-dimensional complex nodes in the given embedding.
The last argument is the geometric step over ℂ. No compatibility across
embeddings or specializations, nor a chosen part, is required. -/
theorem complex_patches_of_nodes [S.IsSeparated] [IsAffineHom D.p] [LocallyOfFiniteType D.p]
    (h : ∀ {Y : Scheme.{0}} {y : Y ⟶ Sp ℂ} {c : Y ⟶ D.U}
      (ec : y ≫ Sp.map (algebraMap K ℂ) ≫ b = c ≫ D.p)
      [IsAffine Y] [LocallyOfFiniteType y] [AlgebraicGeometry.IsReduced Y]
      [IsClosedImmersion (prod.lift y c)], NodeSaturated D c y →
      ∀ (B : AtlasAction D c y) (N : NormalModification B), N.O = y.smoothLocus →
      ∀ (_C : Positive.Active.Part (N.complex ec)),
        ComplexWindow N.action (N.O.ι.fromNormalization ⁻¹ᵁ N.O)) : ComplexPatches D b := by
  intro W w α e hw hr hd hs ha ht B M hm _
  let i := Sp.map (algebraMap K ℂ)
  let v := pullback.fst w i
  let r := pullback.snd w i
  have sq := IsPullback.of_hasPullback w i
  obtain ⟨haf,hft,_⟩ := node_affine_finiteType_baseChange e sq
  have := node_isReduced_baseChange e sq
  have hc : IsClosedImmersion (prod.lift r (v ≫ α)) :=
    modification_closed_baseChange sq (node_absolute_closed e)
  have ec : r ≫ i ≫ b = (v ≫ α) ≫ D.p := by
    rw [← Category.assoc, ← sq.w, Category.assoc, e, Category.assoc]
  obtain ⟨N,hn⟩ := (B.baseChange sq).normal_modification
  obtain ⟨C⟩ := N.exists_part ec (positive_field_pullback sq hd)
  exact (M.complex_iff_fibre sq N hm hn).mpr (h ec (hs.baseChange sq) _ N hn C)

#print axioms node_product_closed
#print axioms node_absolute_closed
#print axioms NormalModification.complex_iff_fibre
#print axioms complex_patches_of_nodes
end
end Positive.Whole
