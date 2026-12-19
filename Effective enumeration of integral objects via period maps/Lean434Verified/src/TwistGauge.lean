import TwistEncode
import CechGauge
import CechTwist
open AlgebraicGeometry CategoryTheory Q478.External
namespace Bridge434.Cech
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S}
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {n m : ℕ}
  (e : Fin n ≃ (M ≃ₐ[K] M))
  (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})

theorem identitySource (j : Fin m) :
    arrowSource e r (e.symm 1) j ↔ (r j).val ≫ D.s = x := by
  have hi : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
      𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
  unfold arrowSource
  rw [Equiv.apply_symm_apply, hi, Category.id_comp]

theorem gauge_test (c d : Twist K D x) :
    c.Gauge d ↔ ∃ j, arrowSource e r (e.symm 1) j ∧ ∀ i, ∃ k,
      arrowJoin e r i (encodeTwist e r d i) j k ∧
      arrowJoin e r (e.symm 1) j (encodeTwist e r c i) k := by
  have hi : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
      𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
  simp only [identitySource, arrowJoin, encodeTwist_val, Equiv.apply_symm_apply,
    hi, Category.id_comp]
  constructor
  · rintro ⟨u, hs, ht, hu⟩
    obtain ⟨j,hj⟩ := r.surjective ⟨u,ht⟩
    refine ⟨j, by rw [hj]; exact hs, ?_⟩
    intro i
    rw [hj]
    let v := D.join (c.arrow (e i)) u (by rw [c.target, hs])
    obtain ⟨k,hk⟩ := r.surjective ⟨v, by unfold v; rw [Atlas.join_t, ht]⟩
    refine ⟨k, ?_, ?_⟩
    · refine ⟨by simp [ht,d.source], ?_⟩
      rw [hk]
      exact (hu (e i)).symm
    · exact ⟨by simp [hs,c.target], congrArg Subtype.val hk⟩
  · rintro ⟨j,hj,h⟩
    refine ⟨(r j).val,hj,(r j).property,?_⟩
    intro σ
    obtain ⟨i,rfl⟩ := e.surjective σ
    obtain ⟨k,⟨_,hl⟩,⟨_,hr⟩⟩ := h i
    exact hl.symm.trans hr

#print axioms gauge_test
end
end Bridge434.Cech
