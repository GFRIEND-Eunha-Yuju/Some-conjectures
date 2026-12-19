import ZeroJoinReflect
import ZeroJoinEff

open AlgebraicGeometry CategoryTheory Bridge434.Cech MvPolynomial
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroJoin
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 2600
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false

theorem can_arrow_tables :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) (U A B : Type)
      [CommRing U] [CommRing A] [CommRing B] [Algebra U A] [ERep U]
      (K : Type) [Field K] (M : IntermediateField ℚ ℂ) [NumberField M] [Algebra K M]
      (x : Spec (CommRingCat.of M) ⟶ D.U),
      INPUT n m d k : ℕ, ALL (w : ℕ) (T : Chart D U A B d w k)
        (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      INPUT p : Fin d → MvPolynomial (Fin d ⊕ Fin d) U,
      INPUT q : Fin k → MvPolynomial (Fin d) U,
      ALL (_ : T.JoinRep p) (_ : T.SourceRep q),
      getE T.l ⟶ₑ getE (coord T.u x) ⟶ₑ getE (fun i => ⇑(e i)) ⟶ₑ getE (T.rows r) ⟶ₑ
      getE (arrowJoin e r) ∧ₑ getE (arrowSource e r) ∧ₑ
        getE (fun a => (List.ofFn T.l).map (Twist.sourceCoord r T.u.hom a))) := by
  eff_intro S D U A B _ _ _ _ _ K _ M _ _ x n m d k w T e r p q hp hq hl hx he hr
  eff_split
  · have hj : arrowJoin e r = (fun i a b c =>
        (∀ j, eval₂ (coord T.u x) (T.rows r a) (q j) = e i (coord T.u x (T.l j))) ∧
        ∀ j, T.rows r c j = eval₂ (coord T.u x) (Sum.elim (⇑(e i) ∘ T.rows r b) (T.rows r a)) (p j)) := by
      funext i a b c
      exact propext ((T.join_iff e r hp i a b c).trans
        (and_congr_left' (T.source_iff e r hq i a)))
    rw [hj]
    eff_apply can_join U M (coord T.u x) n m d k (fun i => ⇑(e i)) (T.rows r) p q T.l <;> eff
  eff_split
  · have hs : arrowSource e r = (fun i a =>
        ∀ j, eval₂ (coord T.u x) (T.rows r a) (q j) = e i (coord T.u x (T.l j))) := by
      funext i a
      exact propext (T.source_iff e r hq i a)
    rw [hs]
    eff_apply can_source_eq U M (coord T.u x) n m d k (fun i => ⇑(e i)) (T.rows r) q T.l <;> eff
  · eff_intro a
    rw [List.map_ofFn]
    have hval : Twist.sourceCoord r T.u.hom a ∘ T.l =
        (fun j => eval₂ (coord T.u x) (T.rows r a) (q j)) := by
      funext j
      have hv := T.source_value hq (r a).val j
      rw [(r a).property] at hv
      unfold coord at hv
      rw [Category.assoc] at hv
      exact hv
    rw [hval]
    eff_have hv : getE (fun a j => eval₂ (coord T.u x) (T.rows r a) (q j))
    · eff_apply can_source_values U M (coord T.u x) m d k (T.rows r) q <;> eff
    eff

#print axioms can_arrow_tables
end ZeroJoin
