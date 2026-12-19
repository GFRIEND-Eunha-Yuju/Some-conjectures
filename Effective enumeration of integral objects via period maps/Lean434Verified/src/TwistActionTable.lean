import TwistEncode
import CechTwistIndex
import IntGalIndex

open AlgebraicGeometry CategoryTheory Q478.External
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace Bridge434.Cech
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem can_twist_action :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (K : Type) [Field K] [NumberField K] (M : IntermediateField ℚ ℂ) [NumberField M]
      [Algebra K M] (x : Spec (CommRingCat.of M) ⟶ D.U), nfData M ⟶ₑ INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      getE (fun i => ⇑(e i)) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      ALL (c : Twist K D x), getE (encodeTwist e r c) ⟶ₑ
      ALL (σ : M ≃ₐ[K] M), getE (⇑σ) ⟶ₑ
        getE (fun j : Fin m => r.symm (c.move σ (r j)))) := by
  eff_intro S D _ K _ _ M _ _ x hM n m e r he hj c hc σ hσ
  eff_have hi : getE (e.symm σ)
  · eff_apply can_int_gal_index K M n e σ
    all_goals eff
  eff_intro j
  letI := c.indexAction r
  have eq (k : Fin m) :
      arrowJoin e r (e.symm σ) (encodeTwist e r c (e.symm σ)) j k ↔ σ • j = k := by
    rw [c.indexAction_iff r σ j k]
    unfold arrowJoin
    simp only [encodeTwist_val, Equiv.apply_symm_apply]
    exact ⟨fun h => h.choose_spec, fun h => ⟨by rw [Category.assoc, (r j).property, c.source], h⟩⟩
  eff_obtain k hk : FIND k : Fin m, arrowJoin e r (e.symm σ) (encodeTwist e r c (e.symm σ)) j k
  · eff_search
    · exact ⟨σ • j, (eq _).mpr rfl⟩
    · eff
    · eff

  eff_change getE (σ • j)
  rw [(eq k).mp hk]
  eff

#print axioms can_twist_action
end Bridge434.Cech
