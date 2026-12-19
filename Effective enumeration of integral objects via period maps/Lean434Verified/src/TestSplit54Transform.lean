import TestSplit54Normal

/-! # The equivariant normal strict transform over the node

The node map need not be monic. The ambient projection is assumed to be
an isomorphism only over the indicated open. We record the actual closed
subscheme in the fibre product and the finite birational arrow to it. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Set TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open Positive Positive.Active Positive.Whole Positive.PathGeneration Q478.Res.Glue Q478.Cover
open Positive.TheoremSix.Isolated Strict46
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
namespace Positive.Whole.Split54
open AtlasAction
variable {S X Z M W : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {π : X ⟶ W}
  {b : M ⟶ D.U} {ρ : M ⟶ W} {c : Z ⟶ D.U} {z : Z ⟶ W}
  {A : AtlasAction D a π} {B : AtlasAction D b ρ} {C : AtlasAction D c z}
  {p : M ⟶ X} {i : Z ⟶ X} {V : X.Opens} {O : Z.Opens}

/-- The two dense opens in the definition of birationality. -/
theorem birat_of_iso (q : M ⟶ Z) [IsIso (q ∣_ O)] (d : Dense (O : Set Z))
    (hd : Dense ((q ⁻¹ᵁ O : M.Opens) : Set M)) : Birat q := by
  have : IsDominant O.ι := ⟨by rw [DenseRange,O.range_ι]; exact d⟩
  have di : IsDominant (q ⁻¹ᵁ O).ι := ⟨by rw [DenseRange,(q ⁻¹ᵁ O).range_ι]; exact hd⟩
  refine ⟨_,(q ⁻¹ᵁ O).ι,inferInstance,di,?_,?_⟩ <;>
    rw [← morphismRestrict_ι] <;> infer_instance

/-- Base change and discard vertical components. Both maps are equivariant
    on arbitrary tests; the closure has just one such action. -/
theorem reduced_strict_transform [IsProjective p] [IsIso (p ∣_ V)]
    (hp : B.Equivariant A p) (hi : C.Equivariant A i) (sub : O ≤ i ⁻¹ᵁ V)
    (ds : Dense (O : Set Z)) (sat : C.Saturated O) [AlgebraicGeometry.IsReduced O.toScheme] :
    ∃ (T : Scheme.{0}) (j : T ⟶ pullback p i),
      IsClosedImmersion j ∧ AlgebraicGeometry.IsReduced T ∧
      range j = closure ((pullback.snd p i ⁻¹ᵁ O : (pullback p i).Opens) : Set ↥(pullback p i : Scheme.{0})) ∧
      let q := j ≫ pullback.snd p i
      let f := j ≫ pullback.fst p i
      IsProjective q ∧ Surjective q ∧ IsIso (q ∣_ O) ∧ Dense ((q ⁻¹ᵁ O : T.Opens) : Set T) ∧
        f ≫ p = q ≫ i ∧ ∃! E : AtlasAction D (q ≫ c) (q ≫ z), E.Equivariant C q ∧ E.Equivariant B f := by
  have sq := IsPullback.of_hasPullback p i
  have := MorphismProperty.of_isPullback (P := @IsProjective) sq (inferInstance : IsProjective p)
  have hr := modification_isIso_baseChange sq (inferInstance : IsIso (p ∣_ V))
  have : IsIso (pullback.snd p i ∣_ O) := isIso_restrict_iff.mpr (sub.trans (isIso_restrict_iff.mp hr))
  obtain ⟨T,j,hj,red,eq,pr,sur,iso,hd⟩ := strict_closure (pullback.snd p i) ds
  exact ⟨T,j,hj,red,eq,pr,sur,iso,hd,by rw [Category.assoc,pullback.condition,Category.assoc],
    closure_action hp hi sat j eq hd⟩

section Field
variable {k : Type} [Field k] [CharZero k] [GroupoidLaws D]
  {π : X ⟶ Sp k} {ρ : M ⟶ Sp k} {z : Z ⟶ Sp k} [LocallyOfFiniteType z]
  {A : AtlasAction D a π} {B : AtlasAction D b ρ} {C : AtlasAction D c z}
  [IsProjective p] [IsIso (p ∣_ V)]

/-- Normalization of the actual reduced closure. No smoothness of the
    ambient model and no quasi-projectivity of the node are required here. -/
theorem normalized_closure (hp : B.Equivariant A p) (hi : C.Equivariant A i)
    (sub : O ≤ i ⁻¹ᵁ V) (ds : Dense (O : Set Z)) (sat : C.Saturated O)
    [AlgebraicGeometry.IsReduced O.toScheme] :
    ∃ (T : Scheme.{0}) (j : T ⟶ pullback p i) (N : Scheme.{0}) (n : N ⟶ T),
      IsClosedImmersion j ∧ AlgebraicGeometry.IsReduced T ∧
      range j = closure ((pullback.snd p i ⁻¹ᵁ O : (pullback p i).Opens) : Set ↥(pullback p i : Scheme.{0})) ∧
      nnNormal N ∧ IsFinite n ∧ Surjective n ∧ Birat n ∧
      let q := j ≫ pullback.snd p i
      let f := j ≫ pullback.fst p i
      IsProjective q ∧ Surjective q ∧ IsIso (q ∣_ O) ∧ Birat q ∧ f ≫ p = q ≫ i ∧
      ∃ (E : AtlasAction D (q ≫ c) (q ≫ z)) (H : AtlasAction D ((n ≫ q) ≫ c) ((n ≫ q) ≫ z)),
        E.Equivariant C q ∧ E.Equivariant B f ∧ H.Equivariant E n := by
  obtain ⟨T,j,hj,red,eq,pr,sur,iso,hd,sq,E,⟨l,r⟩,_⟩ := reduced_strict_transform hp hi sub ds sat
  let q := j ≫ pullback.snd p i
  have := IsProjective.isProper q
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ z)
  let U := (q ≫ z).smoothLocus
  let n := U.ι.fromNormalization
  obtain ⟨hn,hf,sn,bn,G,g⟩ := normalization_action E
  refine ⟨T,j,_,n,hj,red,eq,hn,hf,sn,bn,pr,sur,iso,birat_of_iso q ds hd,sq,E,?_⟩
  rw [Category.assoc n q c,Category.assoc n q z]
  exact ⟨G,l,r,g⟩

/-- Uniform result for every dense saturated open of the node in the
    isomorphism locus. The equivalence applies to all its subopens. -/
theorem normal_strict_transform (hp : B.Equivariant A p) (hi : C.Equivariant A i)
    (sub : O ≤ i ⁻¹ᵁ V) (ds : Dense (O : Set Z)) (sat : C.Saturated O)
    [AlgebraicGeometry.IsReduced O.toScheme] :
    ∃ (N : Scheme.{0}) (q : N ⟶ Z) (m : N ⟶ M) (H : AtlasAction D (q ≫ c) (q ≫ z)),
      nnNormal N ∧ IsProper q ∧ Surjective q ∧ Birat q ∧ m ≫ p = q ≫ i ∧
      H.Equivariant C q ∧ H.Equivariant B m ∧
      (∀ U : Z.Opens, U ≤ O → (IsIso (q ∣_ U) ↔ nnNormal U.toScheme)) ∧
      (IsQuasiProjective z → IsProjective q) ∧ (IsFinite i → IsFinite m) := by
  obtain ⟨T,j,hN,n,hj,red,_,hn,hf,sn,bn,pr,sur,iso,bt,sq,E,H,l,r,g⟩ := normalized_closure hp hi sub ds sat
  let q := j ≫ pullback.snd p i
  let f := j ≫ pullback.fst p i
  have := IsProjective.isProper q
  have := LocallyOfFiniteType.isLocallyNoetherian (q ≫ z)
  refine ⟨_,n ≫ q,n ≫ f,H,hn,inferInstance,inferInstance,bn.comp bt,?_,?_,?_,?_,?_,?_⟩
  · rw [Category.assoc n f p,sq,Category.assoc n q i]
  · intro P u x y h; simpa only [Category.assoc] using l (g h)
  · intro P u x y h; simpa only [Category.assoc] using r (g h)
  · intro U hu
    have : IsIso (q ∣_ U) := isIso_restrict_iff.mpr (hu.trans (isIso_restrict_iff.mp iso))
    exact normal_iff_comp hn bn q U
  · intro qp; exact projective_comp_finite z q n
  · intro fi; unfold f; infer_instance

end Field
end Positive.Whole.Split54
end
