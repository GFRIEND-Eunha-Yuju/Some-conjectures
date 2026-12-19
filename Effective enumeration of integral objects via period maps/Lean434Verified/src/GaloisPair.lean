import GaloisMatchGaugeField
import GaloisMatchDiag
import GaloisMatchCover
import CechEffective
import CechAtlas

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {K M : Type} [Field K] [Field M] [Algebra K M]
  {S W : Scheme.{0}} {D : Atlas S}
  (f : W ⟶ Spec (CommRingCat.of K))

theorem galoisPair_over (σ : M ≃ₐ[K] M) :
    Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (Spec.map (CommRingCat.ofHom (algebraMap K M))) = (Spec.map (CommRingCat.ofHom (algebraMap K M))) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact σ.commutes x

def galoisPair (σ : M ≃ₐ[K] M) :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f :=
  pullback.lift (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom))
    (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f)
    (by rw [Category.assoc, galoisPair_over, pullback.condition])

@[reassoc (attr := simp)]
theorem galoisPair_fst (σ : M ≃ₐ[K] M) :
    galoisPair f σ ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) f =
      pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
  pullback.lift_fst .. 

@[reassoc (attr := simp)]
theorem galoisPair_snd (σ : M ≃ₐ[K] M) :
    galoisPair f σ ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f :=
  pullback.lift_snd ..

variable [IsGalois K M]

theorem galoisPair_field {Ω : Type} [Field Ω]
    (i j : Spec (CommRingCat.of Ω) ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f)
    (e : i ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f = j ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f) :
    ∃ σ : M ≃ₐ[K] M, j = i ≫ galoisPair f σ := by
  obtain ⟨σ, hσ⟩ := galois_lifts (i ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) f) (j ≫ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) f)
    (by rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc,
      e, Category.assoc])
  refine ⟨σ, ?_⟩
  apply pullback.hom_ext
  · rw [Category.assoc, galoisPair_fst, ← Category.assoc, ← hσ]
  · rw [Category.assoc, galoisPair_snd, e]

theorem galoisPair_compatible (u : pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ⟶ D.R)
    (x : W ⟶ D.U) (ht : u ≫ D.t = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ≫ x)
    (fixed : ∀ σ : M ≃ₐ[K] M, galoisPair f σ ≫ u = u)
    {Y : Scheme.{0}} (i j : Y ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f)
    (e : i ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f = j ≫ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f) :
    i ≫ u = j ≫ u := by
  apply Q478.GaloisMatch.eq_of_fromSpecResidueField _ _ D.t
  · rw [Category.assoc, Category.assoc, ht, ← Category.assoc, e, Category.assoc]
  intro w
  let r := Y.fromSpecResidueField w
  obtain ⟨σ, hσ⟩ := galoisPair_field f (r ≫ i) (r ≫ j)
    (by rw [Category.assoc, Category.assoc, e])
  change r ≫ i ≫ u = r ≫ j ≫ u
  rw [← Category.assoc r j u, hσ, Category.assoc, fixed, Category.assoc]

theorem galoisPair_desc (u : pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ⟶ D.R)
    (x : W ⟶ D.U) (ht : u ≫ D.t = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ≫ x)
    (fixed : ∀ σ : M ≃ₐ[K] M, galoisPair f σ ≫ u = u) :
    ∃! v : W ⟶ D.R, pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f ≫ v = u := by
  obtain ⟨hq, hs, hf⟩ := field_fpqc (algebraMap K M)
  exact desc_existsUnique (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) f) u
    (galoisPair_compatible (D := D) f u x ht fixed _ _ pullback.condition)

#print axioms galoisPair_desc
end
end Bridge434.Cech
