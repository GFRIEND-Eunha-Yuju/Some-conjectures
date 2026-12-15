import SplitIff
import TwistIntegralReps
open AlgebraicGeometry CategoryTheory Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Bridge434.Cech
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem can_realized_reps :
    Can (ALL (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M]
      [Algebra K M] [IsGalois K M] (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ)),
      nfData K ⟶ₑ nfData M ⟶ₑ INPUT s : List (𝓞 K), INPUT n m : ℕ,
      ALL (D : Atlas (placeOpen K s).toScheme) [GroupoidLaws D]
        (x : Spec (CommRingCat.of M) ⟶ D.U)
        (b : Spec (CommRingCat.of K) ⟶ (placeOpen K s).toScheme)
        (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})
        (A : Type) [CommRing A] [Algebra (𝓞 K) A] (i : D.U ≅ Spec (CommRingCat.of A))
        (l : List A) (_ : i.hom ≫ affineMap (𝓞 K) A = D.p ≫ (placeOpen K s).ι)
        (_ : x ≫ D.p ≫ (placeOpen K s).ι = affineMap (𝓞 K) M)
        (_ : b ≫ (placeOpen K s).ι = affineMap (𝓞 K) K)
        (_ : ∀ u : Spec (CommRingCat.of qbar) ⟶ D.R,
          u ≫ D.t = Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ x →
          ∃ t : {t : Spec (CommRingCat.of M) ⟶ D.R // t ≫ D.t = x},
            Spec.map (CommRingCat.ofHom (inclQbar M).toRingHom) ≫ t.val = u)
        (_ : ∃ a ∈ s, a ≠ 0) (_ : Algebra.adjoin (𝓞 K) {a | a ∈ l} = ⊤),
      getE (fun j => ⇑(e j)) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      getE (fun j => l.map (Twist.sourceCoord r i.hom j)) ⟶ₑ
      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      getE (r.symm ⟨x ≫ D.unit, by simp⟩) ⟶ₑ getE (arrowSource e r) ⟶ₑ
      SOME (k : ℕ) (f : Fin k → Twist K D x),
        ensureE (∀ c : Twist K D x, (c.Realized s b ↔ ∃ j, c.Gauge (f j)) ∧
          ∀ j t, c.Gauge (f j) → c.Gauge (f t) → j = t)
          (getE k ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro K M _ _ _ _ hin hK hM s n m D _ x b e r A _ _ i l hi hx hb h hs hl he hj hv ho hp hu ht
  eff_obtain k f hf (hc) := can_integral_twist_reps (placeOpen K s).toScheme D K M hin x s n m e r A i.hom l
  all_goals try eff
  eff_use k
  eff_use f
  eff_split
  · exact hc
  intro c
  exact ⟨(Twist.realized_iff_passes s c r i hi hx b hb hin h hs l hl).trans (hf c).1,(hf c).2⟩

#print axioms can_realized_reps
end Bridge434.Cech
