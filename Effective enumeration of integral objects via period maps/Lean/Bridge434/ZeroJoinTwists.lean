import ZeroJoinTables
import ZeroJoinUnit
import TwistIntegralReps

open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_chart_twists :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D] (U A B : Type)
      [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [ERep U]
      (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
      (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ))
      (x : Spec (CommRingCat.of M) ⟶ D.U), nfData K ⟶ₑ nfData M ⟶ₑ
      INPUT s : List (𝓞 K), INPUT n m d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k)
        (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      INPUT p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U,
      INPUT q : Fin k → MvPolynomial (Fin d) U,
      ALL (_ : T.JoinRep p) (_ : T.SourceRep q),
      getE T.l ⟶ₑ getE (coord T.u x) ⟶ₑ getE (fun i => ⇑(e i)) ⟶ₑ getE (T.rows r) ⟶ₑ
      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      SOME (t : ℕ) (f : Fin t → Twist K D x),
        ensureE (∀ c : Twist K D x,
          ((∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
            c.integralSheets r T.u.hom (List.ofFn T.l) v.asIdeal) ↔
            ∃ j, c.Gauge (f j)) ∧ ∀ j z, c.Gauge (f j) → c.Gauge (f z) → j = z)
          (getE t ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro S D _ U A B _ _ _ _ _ K M _ _ _ _ hi x hK hM s n m d k w T e r p q hp hq hl hx he hr ho hm
  eff_have ht : getE (arrowJoin e r) ∧ₑ getE (arrowSource e r) ∧ₑ
      getE (fun a => (List.ofFn T.l).map (Twist.sourceCoord r T.u.hom a))
  · eff_apply can_arrow_tables S D U A B K M x n (m+1) d k w T e r p q hp hq <;> eff
  eff_have hu : getE (r.symm ⟨x ≫ D.unit, by simp⟩)
  · eff_apply can_unit S D K M x n (m+1) e r <;> eff
  eff_apply can_integral_twist_reps S D K M hi x s n m e r U T.u.hom (List.ofFn T.l)
  all_goals eff

#print axioms can_chart_twists
end ZeroJoin
