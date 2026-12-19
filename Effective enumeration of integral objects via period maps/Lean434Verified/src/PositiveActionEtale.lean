import PositiveSpreadDiagram

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech

namespace Positive
set_option maxHeartbeats 3500000
set_option synthInstance.maxSize 2400
set_option backward.isDefEq.respectTransparency false

variable {S W Y : Scheme.{0}} {D : Atlas S} {a : W ⟶ D.U} {π : W ⟶ Y}

private theorem action_comp_id {R U : Scheme.{0}} {s t : R ⟶ U}
    {c : W ⟶ U} [Mono (prod.lift π c)]
    (h : pullback t c ⟶ W) (v : pullback s c ⟶ W)
    (hπ : h ≫ π = pullback.snd t c ≫ π)
    (hc : h ≫ c = pullback.fst t c ≫ s)
    (vπ : v ≫ π = pullback.snd s c ≫ π)
    (vc : v ≫ c = pullback.fst s c ≫ t) :
    pullback.lift (pullback.fst t c) h hc.symm ≫
      pullback.lift (pullback.fst s c) v vc.symm = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.id_comp]
  · rw [Category.assoc, pullback.lift_snd, Category.id_comp]
    apply (cancel_mono (prod.lift π c)).mp
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, vπ, pullback.lift_snd_assoc, hπ]
    · simp only [Category.assoc, prod.lift_snd, vc, pullback.lift_fst_assoc,
        pullback.condition]

theorem action_etale_of_eq [Mono (prod.lift π a)]
    (h : pullback D.t a ⟶ W)
    (hπ : h ≫ π = pullback.snd D.t a ≫ π)
    (ha : h ≫ a = pullback.fst D.t a ≫ D.s) : Etale h := by
  let u : pullback D.s a ⟶ pullback D.t a :=
    pullback.lift (pullback.fst D.s a ≫ D.inv) (pullback.snd D.s a)
      (by rw [Category.assoc, D.inv_t, pullback.condition])
  have vπ : (u ≫ h) ≫ π = pullback.snd D.s a ≫ π := by
    rw [Category.assoc, hπ, ← Category.assoc]
    unfold u
    rw [pullback.lift_snd]
  have va : (u ≫ h) ≫ a = pullback.fst D.s a ≫ D.t := by
    rw [Category.assoc, ha, ← Category.assoc]
    unfold u
    rw [pullback.lift_fst, Category.assoc, D.inv_s]
  let e : pullback D.t a ≅ pullback D.s a :=
    ⟨pullback.lift _ _ ha.symm, pullback.lift _ _ va.symm,
      action_comp_id h (u ≫ h) hπ ha vπ va, action_comp_id (u ≫ h) h vπ va hπ ha⟩
  have he : e.hom ≫ pullback.snd D.s a = h := pullback.lift_snd _ _ ha.symm
  have : Etale (pullback.snd D.s a) := MorphismProperty.of_isPullback (P := @Etale)
    (IsPullback.of_hasPullback D.s a) D.sourceEtale
  have iso_etale {P Q : Scheme.{0}} (i : P ≅ Q) : Etale i.hom := by infer_instance
  have : Etale e.hom := iso_etale e
  rw [← he]
  infer_instance

theorem action_etale [Mono (prod.lift π a)] (ha : HasAction D a π) :
    ∃ h : pullback D.t a ⟶ W, Etale h ∧ h ≫ π = pullback.snd D.t a ≫ π ∧
      h ≫ a = pullback.fst D.t a ≫ D.s := by
  obtain ⟨h,hπ,hc⟩ := ha
  exact ⟨h,action_etale_of_eq (D := D) h hπ hc,hπ,hc⟩

end Positive


