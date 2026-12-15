import SplitDatum
import SplitFixed
open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 1800
variable {S A W : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S} {a : A ⟶ S}
variable (z : pullback (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ⟶ D.R)
  (x : Spec (CommRingCat.of M) ⟶ D.U)
  (ht : z ≫ D.t = pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ x)
  (u : (M ≃ₐ[K] M) → (Spec (CommRingCat.of M) ⟶ D.R))
  (eqv : ∀ σ, ∃ e, D.join (galoisPair (pullback.fst f a) σ ≫ z)
    (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ u σ) e = z)

open OAI.NumberTheory.Transcendence
include eqv in
theorem split_extend [IsGalois K M] [QuasiCompact f] [QuasiSeparated f] [Smooth a]
    (hf : IntegralLLP f) (obj : A ⟶ D.U) (ho : obj ≫ D.p = a)
    (hs : z ≫ D.s = pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f a) ≫ pullback.snd f a ≫ obj) :
    ∃ d : Datum D a, d.obj = obj ∧
      pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K M))) (pullback.fst f (base a)) ≫ pullback.snd f (base a) ≫ d.arrow =
        splitRatio (D := D) z x ht := by
  obtain ⟨_,hsur,hflat⟩ := field_fpqc (algebraMap K M)
  obtain ⟨v,hv,_⟩ := galoisPair_desc (D := D) (pullback.fst f (base a))
    (splitRatio (D := D) z x ht) _ (splitRatio_t (D := D) z x ht obj hs)
    (splitRatio_fixed (D := D) z x ht u eqv)
  obtain ⟨g,hg,ha⟩ := split_generic (D := D) z x ht obj hs ho v hv
  obtain ⟨d,hd,he⟩ := extend_datum hf g
  exact ⟨d,hd.trans hg,by rw [he,ha,hv]⟩

#print axioms split_extend
end
end Bridge434.Cech
