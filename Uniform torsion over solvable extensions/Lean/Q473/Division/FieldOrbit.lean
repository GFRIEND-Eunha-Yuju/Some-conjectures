import Mathlib

/-! Two geometric points over the same scheme point are conjugate.
    This applies even when the point of the scheme is not rational. -/

noncomputable section
open CategoryTheory AlgebraicGeometry

namespace Q473.Division

variable {F L : Type} [Field F] [Field L] [Algebra F L] [Normal F L]

private theorem conjugate_embeddings {R : Type} [Field R] [Algebra F R]
    (a b : R →ₐ[F] L) : ∃ s : L ≃ₐ[F] L, ∀ x, s (a x) = b x := by
  letI : Algebra R L := a.toRingHom.toAlgebra
  letI : IsScalarTower F R L :=
    IsScalarTower.of_algebraMap_eq (fun x => (a.commutes x).symm)
  let s := b.liftNormal L
  exact ⟨AlgEquiv.ofBijective s (AlgHom.normal_bijective F L L s),
    fun x => b.liftNormal_commutes L x⟩

private theorem conjugate_residue_embeddings {R : Type} [Field R]
    (t : CommRingCat.of F ⟶ CommRingCat.of R) (a b : CommRingCat.of R ⟶ CommRingCat.of L)
    (ha : t ≫ a = CommRingCat.ofHom (algebraMap F L))
    (hb : t ≫ b = CommRingCat.ofHom (algebraMap F L)) :
    ∃ s : L ≃ₐ[F] L, a ≫ CommRingCat.ofHom s.toAlgHom.toRingHom = b := by
  letI : Algebra F R := t.hom.toAlgebra
  let i : R →ₐ[F] L := { a.hom with
    commutes' := fun x => congrArg (fun u : CommRingCat.of F ⟶ CommRingCat.of L => u.hom x) ha }
  let j : R →ₐ[F] L := { b.hom with
    commutes' := fun x => congrArg (fun u : CommRingCat.of F ⟶ CommRingCat.of L => u.hom x) hb }
  obtain ⟨s, hs⟩ := conjugate_embeddings i j
  exact ⟨s, CommRingCat.hom_ext (RingHom.ext hs)⟩

theorem same_point_conjugate {X : Scheme} (v : X ⟶ Spec (.of F))
    (p q : Spec (.of L) ⟶ X)
    (hp : p ≫ v = Spec.map (CommRingCat.ofHom (algebraMap F L)))
    (hq : q ≫ v = Spec.map (CommRingCat.ofHom (algebraMap F L)))
    (h : p (IsLocalRing.closedPoint L) = q (IsLocalRing.closedPoint L)) :
    ∃ s : L ≃ₐ[F] L, Spec.map (CommRingCat.ofHom s.toAlgHom.toRingHom) ≫ p = q := by
  obtain ⟨⟨x, a⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective p
  obtain ⟨⟨y, b⟩, rfl⟩ := (Scheme.SpecToEquivOfField L X).symm.surjective q
  have hxy : x = y :=
    (X.fromSpecResidueField_apply x (Spec.map a (IsLocalRing.closedPoint L))).symm.trans
      (h.trans (X.fromSpecResidueField_apply y (Spec.map b (IsLocalRing.closedPoint L))))
  subst y
  let t := Spec.preimage (X.fromSpecResidueField x ≫ v)
  have ht (c : X.residueField x ⟶ .of L)
      (hc : (Spec.map c ≫ X.fromSpecResidueField x) ≫ v =
        Spec.map (CommRingCat.ofHom (algebraMap F L))) :
      t ≫ c = CommRingCat.ofHom (algebraMap F L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, show Spec.map t = X.fromSpecResidueField x ≫ v from Spec.map_preimage _,
      ← Category.assoc]
    exact hc
  obtain ⟨s, hs⟩ := conjugate_residue_embeddings (R := X.residueField x) t a b (ht a hp) (ht b hq)
  refine ⟨s, ?_⟩
  change Spec.map _ ≫ Spec.map a ≫ X.fromSpecResidueField x =
    Spec.map b ≫ X.fromSpecResidueField x
  rw [← Category.assoc, ← Spec.map_comp, hs]

end Q473.Division

