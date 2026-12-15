import CrossGaugeRatio
import GaloisMatchCocycle

open AlgebraicGeometry CategoryTheory
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b} {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (G : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (ha : F.anchor = G.anchor) {W V : Scheme.{0}}
  (g : W ⟶ Spec (CommRingCat.of M)) (u : W ⟶ A) (v : W ⟶ B)
  (hu : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = u ≫ a)
  (hv : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = v ≫ b)

def crossVal : W ⟶ D.R :=
  crossRatio D (F.val g u hu) (G.val g v hv)
    (by rw [← F.anchor_restrict, ← G.anchor_restrict, ha])

private theorem ratio_congr {r s r' s' : W ⟶ D.R}
    {h : r ≫ D.s = s ≫ D.s} {h' : r' ≫ D.s = s' ≫ D.s}
    (hr : r = r') (hs : s = s') :
    crossRatio D r s h = crossRatio D r' s' h' := by
  subst r'
  subst s'
  rfl

theorem crossVal_pre (k : V ⟶ W) :
    k ≫ crossVal F G ha g u v hu hv =
      crossVal F G ha (k ≫ g) (k ≫ u) (k ≫ v) (by simp [hu]) (by simp [hv]) := by
  unfold crossVal
  rw [crossRatio_pre]
  exact ratio_congr (D := D) (F.natural k g u hu) (G.natural k g v hv)

theorem crossVal_galois (he : ∀ σ, F.galoisArrow σ = G.galoisArrow σ) (σ : M ≃ₐ[K] M) :
    crossVal F G ha (g ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)) u v
      (by rw [Category.assoc, Datum.Frame.galois_over, hu])
      (by rw [Category.assoc, Datum.Frame.galois_over, hv]) =
    crossVal F G ha g u v hu hv := by
  have hF : ∃ h : F.CanAct (G.galoisArrow σ), F.act (G.galoisArrow σ) h =
      F.restrict _ (Datum.Frame.galois_over (b := f) σ) := by
    rw [← he σ]
    exact F.transition_spec _ (Datum.Frame.galois_over (b := f) σ)
  obtain ⟨h, hf⟩ := hF
  obtain ⟨j, hj⟩ := G.transition_spec _ (Datum.Frame.galois_over (b := f) σ)
  unfold crossVal
  refine Eq.trans ?_ (crossRatio_left (D := D) (F.val g u hu) (G.val g v hv)
    (g ≫ G.galoisArrow σ) (h g u hu) (j g v hv))
  apply ratio_congr (D := D)
  · exact congrArg (fun H : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f) =>
      H.val g u hu) hf.symm
  · exact congrArg (fun H : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f) =>
      H.val g v hv) hj.symm

#print axioms crossVal_pre
#print axioms crossVal_galois
end
end Bridge434.Cech
