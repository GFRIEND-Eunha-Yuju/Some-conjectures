import PositiveRETEquiv

open AlgebraicGeometry CategoryTheory

namespace Positive
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem ret_action_bridge {T X : SchFT ℂ} {E G : Type} [TopologicalSpace E] [Group G]
    (f : T ⟶ X) [Etale f.hom] [IsSeparated f.hom] (u : T.ratPt ≃ₜ E)
    (b : G → E → E) (hc : ∀ g, Continuous (b g)) (h1 : ∀ x, b 1 x = x)
    (hm : ∀ g h x, b (g * h) x = b g (b h x))
    (hover : ∀ g x, f.pt x = f.pt (u.symm (b g (u x)))) :
    ∃ a : G → (T ⟶ T), a 1 = 𝟙 T ∧ (∀ g h, a (g * h) = a h ≫ a g) ∧
      (∀ g, a g ≫ f = f) ∧ ∀ g (x : T.ratPt), u ((a g).pt x) = b g (u x) := by
  choose a ha he using fun g => ret_full f f (fun x => u.symm (b g (u x)))
    (u.symm.continuous.comp ((hc g).comp u.continuous)) (hover g)
  refine ⟨a, ?_, ?_, ha, ?_⟩
  · apply ret_faithful f _ _ (by rw [ha, Category.id_comp])
    intro x
    rw [he, h1, u.symm_apply_apply, SFT.pt_id]
  · intro g h
    symm
    apply ret_cocycle f f f (a h) (a g) (a (g * h)) (ha h) (ha g) (ha _)
    intro x
    rw [he g, he h, he (g * h), u.apply_symm_apply, hm]
  · intro g x
    rw [he, u.apply_symm_apply]

#print axioms ret_action_bridge
end Positive
