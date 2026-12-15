import TwistActionTable
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Effective
namespace ZeroJoin
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{0}} {D : Atlas S} [GroupoidLaws D]
  {K M : Type} [Field K] [Field M] [Algebra K M]
  {x : Spec (CommRingCat.of M) ⟶ D.U} {n m : ℕ}
  (e : Fin n ≃ (M ≃ₐ[K] M))
  (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x})

theorem idempotent_unit {V : Scheme.{0}} (a : V ⟶ D.R) (h : a ≫ D.t = a ≫ D.s)
    (he : a = D.join a a h) : a = a ≫ D.t ≫ D.unit := by
  have k : (a ≫ D.inv) ≫ D.t = a ≫ D.s := by simp
  calc
    a = D.join (a ≫ D.s ≫ D.unit) a (by simp) := (GroupoidLaws.left (D := D) a).symm
    _ = D.join (D.join (a ≫ D.inv) a k) a (by simp [h]) := by
      apply Datum.join_congr
      · rw [GroupoidLaws.inverse', ← Category.assoc, ← Category.assoc, h]
      · rfl
    _ = D.join (a ≫ D.inv) (D.join a a h) (by simp) := GroupoidLaws.assoc (D := D) _ _ _ k h
    _ = D.join (a ≫ D.inv) a k := Datum.join_congr rfl he.symm
    _ = a ≫ D.t ≫ D.unit := GroupoidLaws.inverse' (D := D) a

theorem unit_iff (a : Fin m) :
    arrowJoin e r (e.symm 1) a a a ↔ a = r.symm ⟨x ≫ D.unit, by simp⟩ := by
  have hi : Spec.map (CommRingCat.ofHom (1 : M ≃ₐ[K] M).toRingHom) =
      𝟙 (Spec (CommRingCat.of M)) := Spec.map_id _
  simp only [arrowJoin, Equiv.apply_symm_apply, hi, Category.id_comp]
  constructor
  · rintro ⟨h, he⟩
    apply r.injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    have ha := idempotent_unit (D := D) (r a).val h he
    rwa [← Category.assoc, (r a).property] at ha
  · intro ha
    have he : (r a).val = x ≫ D.unit := by rw [ha, Equiv.apply_symm_apply]
    refine ⟨by simp [he], ?_⟩
    exact (GroupoidLaws.right (D := D) (r a).val).symm.trans
      (Datum.join_congr rfl (by rw [← Category.assoc, (r a).property, ← he]))

theorem can_unit :
    Can (ALL (S : Scheme.{0}) (D : Atlas S) [GroupoidLaws D]
      (K M : Type) [Field K] [Field M] [Algebra K M]
      (x : Spec (CommRingCat.of M) ⟶ D.U), INPUT n m : ℕ,
      ALL (e : Fin n ≃ (M ≃ₐ[K] M))
        (r : Fin m ≃ {a : Spec (CommRingCat.of M) ⟶ D.R // a ≫ D.t = x}),
      getE (e.symm 1) ⟶ₑ getE (arrowJoin e r) ⟶ₑ
      getE (r.symm ⟨x ≫ D.unit, by simp⟩)) := by
  eff_intro S D _ K M _ _ _ x n m e r hi hj
  eff_obtain a ha : FIND a : Fin m, arrowJoin e r (e.symm 1) a a a
  · eff_search
    · exact ⟨_, (unit_iff e r _).mpr rfl⟩
    · eff
    · eff
  rw [← (unit_iff e r a).mp ha]
  eff

#print axioms can_unit
end ZeroJoin

