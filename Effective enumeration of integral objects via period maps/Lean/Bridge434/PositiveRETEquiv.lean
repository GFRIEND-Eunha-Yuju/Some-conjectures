import PositiveRETMapFull

open AlgebraicGeometry CategoryTheory
namespace Positive
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem ret_equiv {T V B : SchFT ℂ} (f : T ⟶ B) (q : V ⟶ B)
    [Etale f.hom] [Etale q.hom] [IsSeparated f.hom] [IsSeparated q.hom]
    (u : T.ratPt ≃ₜ V.ratPt) (h : ∀ x, f.pt x = q.pt (u x)) :
    ∃! a : T ≅ V, a.hom ≫ q = f ∧ ∀ x : T.ratPt, a.hom.pt x = u x := by
  obtain ⟨a,ha,ea⟩ := ret_full f q u u.continuous h
  have hh (x : V.ratPt) : q.pt x = f.pt (u.symm x) := by rw [h, u.apply_symm_apply]
  obtain ⟨b,hb,eb⟩ := ret_full q f u.symm u.symm.continuous hh
  have hab : a ≫ b = 𝟙 T := by
    apply ret_faithful f _ _ (by rw [Category.assoc,hb,ha,Category.id_comp])
    intro x
    rw [SFT.pt_comp,ea,eb,u.symm_apply_apply]
    rfl
  have hba : b ≫ a = 𝟙 V := by
    apply ret_faithful q _ _ (by rw [Category.assoc,ha,hb,Category.id_comp])
    intro x
    rw [SFT.pt_comp,eb,ea,u.apply_symm_apply]
    rfl
  refine ⟨⟨a,b,hab,hba⟩,⟨ha,ea⟩,?_⟩
  rintro v ⟨hv,ev⟩
  apply Iso.ext
  exact ret_faithful q v.hom a (hv.trans ha.symm) (fun x => (ev x).trans (ea x).symm)

theorem ret_cocycle {T V W B : SchFT ℂ} (f : T ⟶ B) (q : V ⟶ B) (r : W ⟶ B)
    [Etale r.hom] (a : T ⟶ V) (b : V ⟶ W) (c : T ⟶ W)
    (ha : a ≫ q = f) (hb : b ≫ r = q) (hc : c ≫ r = f)
    (h : ∀ x : T.ratPt, b.pt (a.pt x) = c.pt x) :
    a ≫ b = c := by
  apply ret_faithful r _ _ (by rw [Category.assoc,hb,ha,hc])
  intro x
  rw [SFT.pt_comp]
  exact h x

#print axioms ret_equiv
#print axioms ret_cocycle
end Positive
