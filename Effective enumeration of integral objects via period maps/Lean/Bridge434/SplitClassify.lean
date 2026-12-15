import SplitIff
import SplitGenerators
import SplitSurj
import ZeroInputTwists
import IntGalTable
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
noncomputable section
set_option maxHeartbeats 7500000
set_option synthInstance.maxSize 3000
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

theorem can_classify_at :
    Can (ALL (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M]
      [Algebra K M] [IsGalois K M] (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ)),
      nfData K ⟶ₑ nfData M ⟶ₑ INPUT s : List (𝓞 K), INPUT m d k : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (U A B : Type) [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [Algebra (𝓞 K) U]
        (w : ℕ) (T : Chart D U A B d w k)
        (x : Spec (CommRingCat.of M) ⟶ D.U)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})
        (_ : T.u.hom ≫ affineMap (𝓞 K) U = D.p ≫ (placeOpen K s).ι)
        (_ : x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
        (_ : ∀ u : Spec (CommRingCat.of qbar) ⟶ D.R, u ≫ D.t = jointBase M ≫ x →
          ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = x}, jointBase M ≫ t.val = u)
        (_ : ∃ a ∈ s, a ≠ 0),
      INPUT p : Fin d → Code, INPUT q : Fin k → Code,
      ALL (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      getE (fun j => coord T.u x (T.l j)) ⟶ₑ getE (T.rows r) ⟶ₑ
      SOME (n : ℕ) (e : Fin n ≃ (M ≃ₐ[K] M)) (t : ℕ) (f : Fin t → Twist K D x),
        ensureE (∀ c : Twist K D x, (c.Realized s b ↔ ∃ j, c.Gauge (f j)) ∧
          ∀ j z, c.Gauge (f j) → c.Gauge (f z) → j = z)
          (getE n ∧ₑ getE (fun i => ⇑(e i)) ∧ₑ getE t ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro K M _ _ _ _ hin hK hM s m d k D _ U A B _ _ _ _ _ w T x b r hi hx hb h hs p q hp hq hz hr
  eff_obtain n e := can_int_gal_table K M hin
  · eff
  · eff
  eff_obtain t f hf (hc) := can_input_twists (placeOpen K s).toScheme D U A B K M hin x s n m d k w T e r p q hp hq
  all_goals try eff
  eff_use n
  eff_use e
  eff_use t
  eff_use f
  eff_split
  · eff_split
    · eff
    eff_split
    · eff
    eff
  intro c
  exact ⟨(Twist.realized_iff_passes s c r T.u hi hx b hb hin h hs _ (T.generate_over (𝓞 K))).trans
    (hf c).1,(hf c).2⟩

#print axioms can_classify_at
end
end ZeroJoin
