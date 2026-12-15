import TwistDecode
import IntGalTable
open AlgebraicGeometry CategoryTheory Q478.External
open OAI.NumberTheory.Transcendence.Effective
namespace Bridge434.Cech
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem can_enumerate_twists :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) (K M : Type) [Field K] [Field M] [Algebra K M]
      (x : Spec (CommRingCat.of M) ⟶ D.U), INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      getE (r.symm ⟨x ≫ D.unit, by simp⟩) ⟶ₑ getE (arrowSource e r) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      SOME (k : ℕ) (f : Fin k ≃ Twist K D x),
        getE k ∧ₑ getE (fun i => encodeTwist e r (f i))) := by
  eff_intro S D K M _ _ _ x n m e r ho hp hu hs hj
  eff_obtain k f (hf) := can_list_twists n m (e.symm 1) (fun i j => e.symm (e i * e j))
    (r.symm ⟨x ≫ D.unit, by simp⟩) (arrowSource e r) (arrowJoin e r)
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_use k
  eff_use f.trans (twistEquiv e r).symm
  eff_split
  · eff
  · have he : (fun i => encodeTwist e r ((f.trans (twistEquiv e r).symm) i)) =
        (fun i => (f i).val) := by
      funext i
      exact congrArg Subtype.val ((twistEquiv e r).apply_symm_apply (f i))
    rw [he]
    eff

#print axioms can_enumerate_twists
end Bridge434.Cech
