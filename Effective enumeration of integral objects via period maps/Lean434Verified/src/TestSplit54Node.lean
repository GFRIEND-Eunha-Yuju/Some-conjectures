import TestSplit54Transform

/-! # Equivariant strict transform of a reduced node

The actual closure is taken over the whole inverse image of the ambient
open. Only *after* normalization do we intersect with the smooth locus of
the node to give a canonical dense saturated isomorphism open. -/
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
variable {S X Z M : Scheme.{0}} {D : Atlas S} {a : X ⟶ D.U} {b : M ⟶ D.U} {c : Z ⟶ D.U}
  {k : Type} [Field k] [CharZero k] [GroupoidLaws D]
  {π : X ⟶ Sp k} {ρ : M ⟶ Sp k} {z : Z ⟶ Sp k} [LocallyOfFiniteType z]
  {A : AtlasAction D a π} {B : AtlasAction D b ρ} {C : AtlasAction D c z}
  {p : M ⟶ X} {i : Z ⟶ X} {V : X.Opens} [IsProjective p] [IsIso (p ∣_ V)]
  [AlgebraicGeometry.IsReduced Z]

/-- For arbitrary reduced nodes, the result is proper and is projective if
    the node is quasi-projective. Density is only required on the node. -/
theorem smooth_strict_transform (hp : B.Equivariant A p) (hi : C.Equivariant A i)
    (st : A.Saturated V) (d : Dense ((i ⁻¹ᵁ V : Z.Opens) : Set Z)) :
    let O := i ⁻¹ᵁ V ⊓ z.smoothLocus
    Dense (O : Set Z) ∧ C.Saturated O ∧
    ∃ (N : Scheme.{0}) (q : N ⟶ Z) (m : N ⟶ M) (H : AtlasAction D (q ≫ c) (q ≫ z)),
      nnNormal N ∧ IsProper q ∧ Surjective q ∧ Birat q ∧ IsIso (q ∣_ O) ∧
      Dense ((q ⁻¹ᵁ O : N.Opens) : Set N) ∧ H.Saturated (q ⁻¹ᵁ O) ∧
      m ≫ p = q ≫ i ∧ H.Equivariant C q ∧ H.Equivariant B m ∧
      (∀ U : Z.Opens, U ≤ i ⁻¹ᵁ V → (IsIso (q ∣_ U) ↔ nnNormal U.toScheme)) ∧
      (IsQuasiProjective z → IsProjective q) ∧ (IsFinite i → IsFinite m) := by
  let O := i ⁻¹ᵁ V ⊓ z.smoothLocus
  have ds : Dense (O : Set Z) :=
    d.inter_of_isOpen_left z.dense_smoothLocus_of_perfectField (i ⁻¹ᵁ V).isOpen
  have sat := hi.saturated_preimage st
  have so : C.Saturated O := sat.inf (smooth_sat C)
  have sm : Smooth (O.ι ≫ z) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff,← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ ↦ x.property.2
  have no : nnNormal O.toScheme := fun x ↦
    ⟨((O.ι ≫ z).smoothAt x).isDomain,normal_of_smooth (O.ι ≫ z) x⟩
  have := isReduced_of_isOpenImmersion (i ⁻¹ᵁ V).ι
  obtain ⟨N,q,m,H,hn,pr,sur,br,sq,hq,hm,iff,proj,fin⟩ :=
    normal_strict_transform hp hi (V := V) le_rfl d sat
  exact ⟨ds,so,N,q,m,H,hn,pr,sur,br,(iff O inf_le_left).mpr no,birat_dense br ds,
    hq.saturated_preimage so,sq,hq,hm,iff,proj,fin⟩

/-- Direct form for a closed affine node, with the map to the ambient
    projective modification finite and both maps equivariant. -/
theorem node_strict_transform [IsAffine Z] [IsClosedImmersion i]
    (hp : B.Equivariant A p) (hi : C.Equivariant A i)
    (st : A.Saturated V) (d : Dense ((i ⁻¹ᵁ V : Z.Opens) : Set Z)) :
    let O := i ⁻¹ᵁ V ⊓ z.smoothLocus
    Dense (O : Set Z) ∧ C.Saturated O ∧
    ∃ (N : Scheme.{0}) (q : N ⟶ Z) (m : N ⟶ M) (H : AtlasAction D (q ≫ c) (q ≫ z)),
      nnNormal N ∧ IsProjective q ∧ Surjective q ∧ Birat q ∧ IsIso (q ∣_ O) ∧
      Dense ((q ⁻¹ᵁ O : N.Opens) : Set N) ∧ H.Saturated (q ⁻¹ᵁ O) ∧
      IsFinite m ∧ m ≫ p = q ≫ i ∧ H.Equivariant C q ∧ H.Equivariant B m := by
  obtain ⟨ds,so,N,q,m,H,hn,_,sur,br,iso,dd,hs,sq,hq,hm,_,proj,fin⟩ :=
    smooth_strict_transform hp hi st d
  exact ⟨ds,so,N,q,m,H,hn,proj (IsQuasiProjective.of_affine z),sur,br,iso,dd,hs,
    fin inferInstance,sq,hq,hm⟩

end Positive.Whole.Split54
end
