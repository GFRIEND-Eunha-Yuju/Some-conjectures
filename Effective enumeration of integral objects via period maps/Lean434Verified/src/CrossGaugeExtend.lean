import CrossGaugeIso
import CechExtend
import GaloisMatchCover

open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace Bridge434.Cech

set_option maxHeartbeats 3600000
set_option synthInstance.maxSize 1600
set_option backward.isDefEq.respectTransparency false

variable {S A B : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {a : A ⟶ S} [Etale a] {b : B ⟶ S} [Etale b]
  {d : Datum D a} {e : Datum D b}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {f : Spec (CommRingCat.of K) ⟶ S} [QuasiCompact f] [QuasiSeparated f]

theorem crossIso_extend (hf : IntegralLLP f) (r : pullback a b ⟶ D.R)
    (hs : r ≫ D.s = pullback.fst a b ≫ d.obj)
    (ht : r ≫ D.t = pullback.snd a b ≫ e.obj)
    (hn : ∀ {W : Scheme.{0}} (g : W ⟶ Spec (CommRingCat.of M)) (i j : W ⟶ pullback a b)
      (hi : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = i ≫ pullback.fst a b ≫ a)
      (hj : g ≫ Spec.map (CommRingCat.ofHom (algebraMap K M)) ≫ f = j ≫ pullback.fst a b ≫ a),
      CrossSquare d e r hs ht i j (hi.symm.trans hj)) : Nonempty (CrossIso d e) := by
  let q := pullback.fst a b ≫ a
  let p := Spec.map (CommRingCat.ofHom (algebraMap K M))
  have main : CrossSquare d e r hs ht (p1 q) (p2 q) (p1_base q) := by
    unfold CrossSquare
    apply arrow_unique D.s D.t D.over (overlap_llp hf q q)
    · simp only [CrossLeft, CrossRight, Atlas.join_s, Datum.transport_s, Category.assoc, hs]
    · simp only [CrossLeft, CrossRight, Atlas.join_t, Datum.transport_t, Category.assoc, ht]
    · let u := pullback.fst f (base q)
      let v := pullback.snd f (base q)
      let z := pullback.snd p u
      let g := pullback.fst p u
      obtain ⟨_, hp, hflat⟩ := field_fpqc (algebraMap K M)
      haveI : Surjective p := hp
      haveI : Flat p := hflat
      haveI : Epi z := Flat.epi_of_flat_of_surjective z
      have hz : g ≫ p = z ≫ u := pullback.condition
      have hv : u ≫ f = v ≫ p1 q ≫ q := pullback.condition
      have hi : g ≫ p ≫ f = (z ≫ v) ≫ p1 q ≫ q := by
        rw [← Category.assoc, hz, Category.assoc, hv, Category.assoc]
      have hj : g ≫ p ≫ f = (z ≫ v) ≫ p2 q ≫ q := by rw [hi, p1_base]
      apply (cancel_epi z).mp
      rw [← Category.assoc z, ← Category.assoc z, crossLeft_pre, crossRight_pre]
      exact hn g ((z ≫ v) ≫ p1 q) ((z ≫ v) ≫ p2 q)
        (by rw [Category.assoc]; exact hi) (by rw [Category.assoc]; exact hj)
  refine ⟨⟨r, hs, ht, ?_⟩⟩
  intro W i j h
  let k := pullback.lift i j (show i ≫ q = j ≫ q from h)
  have hi : k ≫ p1 q = i := pullback.lift_fst _ _ _
  have hj : k ≫ p2 q = j := pullback.lift_snd _ _ _
  unfold CrossSquare at main
  have hk := congrArg (fun l => k ≫ l) main
  try dsimp only at hk
  rw [crossLeft_pre, crossRight_pre] at hk
  simpa only [CrossSquare, hi, hj] using hk

#print axioms crossIso_extend
end Bridge434.Cech

