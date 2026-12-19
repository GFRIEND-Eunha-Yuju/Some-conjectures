import TwistMinimal

open AlgebraicGeometry CategoryTheory Q478.External
open OAI.NumberTheory.Transcendence.Effective
namespace Bridge434.Cech
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2000
set_option backward.isDefEq.respectTransparency false

theorem can_twist_reps :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (K M : Type) [Field K] [Field M] [Algebra K M]
      (x : Spec (CommRingCat.of M) ⟶ D.U), INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      getE (e.symm 1) ⟶ₑ getE (fun i j => e.symm (e i * e j)) ⟶ₑ
      getE (r.symm ⟨x ≫ D.unit, by simp⟩) ⟶ₑ getE (arrowSource e r) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      SOME (k : ℕ) (f : Fin k → Twist K D x),
        ensureE (∀ c : Twist K D x, ∃! i, c.Gauge (f i))
          (getE k ∧ₑ getE (fun i => encodeTwist e r (f i)))) := by
  eff_intro S D _ K M _ _ _ x n m e r ho hp hu hs hj
  eff_obtain k f (hf) := can_enumerate_twists S D K M x n m e r
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  · eff
  let R := fun i j => (f i).Gauge (f j)
  eff_have hR : getE R
  · eff_intro i j
    unfold R
    rw [gauge_test e r]
    eff_change getE (∃ h, arrowSource e r (e.symm 1) h ∧ ∀ a, ∃ b,
      arrowJoin e r a ((fun t => encodeTwist e r (f t)) j a) h b ∧
      arrowJoin e r (e.symm 1) h ((fun t => encodeTwist e r (f t)) i a) b)
    eff
  eff_obtain u g (hg) := can_minimal_rows k R
  · eff
  · eff
  eff_use u
  eff_use fun i => f (g i).val
  eff_split
  · eff_split
    · eff
    · eff_change getE (fun i => (fun j => encodeTwist e r (f j)) ((fun t => (g t).val) i))
      eff
  intro c
  obtain ⟨i,rfl⟩ := f.surjective c
  have he : Equivalence R := ⟨fun j => Twist.gauge_refl (f j),
    fun h => Twist.Gauge.symm h, fun h k => Twist.Gauge.trans h k⟩
  obtain ⟨j,⟨hm,hj⟩,huniq⟩ := unique_minimal he i
  obtain ⟨a,ha⟩ := g.surjective ⟨j,hm⟩
  refine ⟨a, ?_, ?_⟩
  · change R i (g a).val
    rw [ha]
    exact hj
  intro b hb
  apply g.injective
  rw [ha]
  exact Subtype.ext (huniq (g b).val ⟨(g b).property,hb⟩)

#print axioms can_twist_reps
end Bridge434.Cech
