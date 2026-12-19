import ZeroInputDecode
import ZeroInputPoint
import ZeroJoinTwists
open AlgebraicGeometry CategoryTheory Bridge434.Cech Q478.External NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
open OAI.NumberTheory.Transcendence.Arith
namespace ZeroJoin
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_input_twists :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D] (U A B : Type)
      [CommRing U] [CommRing A] [CommRing B] [Algebra U A]
      (K M : IntermediateField ℚ ℂ) [NumberField K] [NumberField M] [Algebra K M] [IsGalois K M]
      (_ : ∀ z : K, (algebraMap K M z : ℂ) = (z : ℂ))
      (x : Spec (CommRingCat.of M) ⟶ D.U), nfData K ⟶ₑ nfData M ⟶ₑ
      INPUT s : List (𝓞 K), INPUT n m d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k)
        (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin (m + 1) ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      INPUT p : Fin d → Code, INPUT q : Fin k → Code,
      ALL (_ : T.JoinRep (fun j => readJoin T.l d (p j)))
        (_ : T.SourceRep (fun j => readPoly T.l d (q j))),
      getE (fun j => coord T.u x (T.l j)) ⟶ₑ getE (fun i => ⇑(e i)) ⟶ₑ getE (T.rows r) ⟶ₑ
      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      SOME (t : ℕ) (f : Fin t → Twist K D x),
        ensureE (∀ c : Twist K D x,
          ((∀ v : FinPlace K, (¬ ∀ a ∈ s, a ∈ v.asIdeal) →
            c.integralSheets r T.u.hom (List.ofFn T.l) v.asIdeal) ↔
            ∃ j, c.Gauge (f j)) ∧ ∀ j z, c.Gauge (f j) → c.Gauge (f z) → j = z)
          (getE t ∧ₑ getE (fun j => encodeTwist e r (f j)))) := by
  eff_intro S D _ U A B _ _ _ _ K M _ _ _ _ hi x hK hM s n m d k w T e r p q hp hq hx he hr ho hm
  letI := baseRep T.l
  eff_have hpoly : getE (readPoly T.l d)
  · eff_apply can_read_poly U k d T.l <;> eff
  eff_have hjoin : getE (readJoin T.l d)
  · eff_apply can_read_join U k d T.l <;> eff
  eff_have hu : getE (coord T.u x)
  · eff_apply can_base_point_nf U k T.l M (coord T.u x) <;> eff
  eff_have hl : getE T.l
  · eff_apply can_base_generators U k T.l
  eff_apply can_chart_twists S D U A B K M hi x s n m d k w T e r
    (fun j => readJoin T.l d (p j)) (fun j => readPoly T.l d (q j)) hp hq <;> eff

#print axioms can_input_twists
end ZeroJoin
