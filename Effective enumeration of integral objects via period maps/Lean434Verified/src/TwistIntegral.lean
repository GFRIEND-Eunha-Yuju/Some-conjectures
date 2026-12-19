import TwistActionTable
import CechGaugeIntegral
import IntSheets
open AlgebraicGeometry CategoryTheory Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace Bridge434.Cech
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 2400
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_twist_integral :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
      (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ))
      (x : Spec (CommRingCat.of M) ⟶ D.U), nfData K ⟶ₑ nfData M ⟶ₑ
      INPUT s : List (𝓞 K), INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})
        (A : Type) [CommRing A] (i : D.U ⟶ Spec (CommRingCat.of A)) (l : List A),
      getE (fun j => ⇑(e j)) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      getE (fun j => l.map (Twist.sourceCoord r i j)) ⟶ₑ
      ALL (c : Twist K D x), getE (encodeTwist e r c) ⟶ₑ
      getE (∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) → c.integralSheets r i l v.asIdeal)) := by
  eff_intro S D _ K M _ _ _ _ hi x hK hM s n m e r A _ i l he hj hl c hc
  letI := c.indexAction r
  eff_apply can_int_sheets K M hi s m (l.map (c.sourceSheets r (c.indexAction_apply r) i))
  · eff
  · eff
  · eff
  · eff
  · eff_intro σ hσ
    eff_apply can_twist_action S D K M x n (m + 1) e r c σ
    all_goals eff
  · simp only [Twist.sourceSheets_map]
    eff

#print axioms can_twist_integral
end Bridge434.Cech
