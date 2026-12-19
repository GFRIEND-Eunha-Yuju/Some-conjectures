import CrossGaugeGeneric
import RecoverSplitLift
import GaloisPair
import CechExtend

open AlgebraicGeometry CategoryTheory Limits
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false
open OAI.NumberTheory.Transcendence
variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] [Surjective a] {b : B ⟶ S} [Etale b] [Surjective b]
  {d : Datum D a} {e : Datum D b}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S}
  (F : d.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))
  (G : e.Frame (Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f))

theorem cross_arrow [IsGalois K M] [QuasiCompact f] [QuasiSeparated f]
    (hf : IntegralLLP f) (ha : F.anchor = G.anchor)
    (he : ∀ σ, F.galoisArrow σ = G.galoisArrow σ) :
    ∃ r : pullback a b ⟶ D.R, r ≫ D.s = pullback.fst a b ≫ d.obj ∧
      r ≫ D.t = pullback.snd a b ≫ e.obj ∧
      ∀ {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of M)) (i : W ⟶ pullback a b)
        (hi : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = i ≫ pullback.fst a b ≫ a),
        i ≫ r = crossVal F G ha g (i ≫ pullback.fst a b) (i ≫ pullback.snd a b)
          (by rw [Category.assoc, hi]) (by rw [Category.assoc, ← pullback.condition, hi]) := by
  let p := Spec.map (CommRingCat.ofHom (algebraMap K M))
  let q := pullback.fst a b ≫ a
  let l := pullback.fst f q
  let m := pullback.snd f q
  let t := pullback.snd p l
  let n := pullback.fst p l
  have hn : n ≫ p = t ≫ l := pullback.condition
  have hl : l ≫ f = m ≫ q := pullback.condition
  have hu : n ≫ p ≫ f = (t ≫ m ≫ pullback.fst a b) ≫ a := by
    rw [← Category.assoc, hn, Category.assoc, hl]
    simp only [q, Category.assoc]
  have hv : n ≫ p ≫ f = (t ≫ m ≫ pullback.snd a b) ≫ b := by
    rw [hu]
    simp only [Category.assoc, pullback.condition]
  let z := crossVal F G ha n (t ≫ m ≫ pullback.fst a b) (t ≫ m ≫ pullback.snd a b) hu hv
  have hz : z ≫ D.t = t ≫ m ≫ pullback.snd a b ≫ e.obj := by
    simp only [z, crossVal, crossRatio_t, G.target, Category.assoc]
  have hs : z ≫ D.s = t ≫ m ≫ pullback.fst a b ≫ d.obj := by
    simp only [z, crossVal, crossRatio_s, F.target, Category.assoc]
  have hfix : ∀ σ : M ≃ₐ[K] M, galoisPair l σ ≫ z = z := by
    intro σ
    unfold z
    rw [crossVal_pre]
    refine Eq.trans ?_ (crossVal_galois F G ha n _ _ hu hv he σ)
    congr 1 <;> simp only [n, t, p, galoisPair_fst, galoisPair_snd_assoc]
  obtain ⟨v, hvz, _⟩ := galoisPair_desc (D := D) l z _ hz hfix
  obtain ⟨_, hp, hflat⟩ := field_fpqc (algebraMap K M)
  haveI : Surjective p := hp
  haveI : Flat p := hflat
  haveI : Epi t := Flat.epi_of_flat_of_surjective t
  have hvs : v ≫ D.s = m ≫ pullback.fst a b ≫ d.obj := by
    apply (cancel_epi t).mp
    rw [← Category.assoc, show t ≫ v = z from hvz, hs]
  have hvt : v ≫ D.t = m ≫ pullback.snd a b ≫ e.obj := by
    apply (cancel_epi t).mp
    rw [← Category.assoc, show t ≫ v = z from hvz, hz]
  obtain ⟨r, ⟨hr, hrs, hrt⟩, _⟩ := arrow_extend D.s D.t D.over (overlap_llp hf a b)
    (pullback.fst a b ≫ d.obj) (pullback.snd a b ≫ e.obj)
    (by rw [Category.assoc, Category.assoc, d.over, e.over, pullback.condition]) v hvs hvt
  refine ⟨r, hrs, hrt, ?_⟩
  intro W g i hi
  have h : t ≫ m ≫ r = z := by rw [show m ≫ r = v from hr]; exact hvz
  have eq := congrArg (fun y => splitLift g i hi ≫ y) h
  dsimp only [t, m, n, l, z] at eq
  rw [splitLift_snd_snd_assoc, crossVal_pre] at eq
  refine eq.trans ?_
  congr 1 <;> simp only [p, q, splitLift_fst, splitLift_snd_snd_assoc]

#print axioms cross_arrow
end
end Bridge434.Cech
