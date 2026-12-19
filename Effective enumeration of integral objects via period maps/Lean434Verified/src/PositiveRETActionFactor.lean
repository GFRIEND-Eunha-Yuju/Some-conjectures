import PositiveRETActionBridge
import PositiveRETActionLift

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem ret_action_factor {T X B N : SchFT ℂ} {E G : Type} [TopologicalSpace E] [Group G]
    (f : T ⟶ X) [Etale f.hom] [IsSeparated f.hom] (r : X ⟶ N)
    (v : T ⟶ B) (p : B ⟶ N) [IsFinite p.hom] (hv : IntegralLLP v.hom)
    (hfac : f ≫ r = v ≫ p) (u : T.ratPt ≃ₜ E) (b : G → E → E)
    (hc : ∀ g, Continuous (b g)) (h1 : ∀ x, b 1 x = x)
    (hm : ∀ g h x, b (g * h) x = b g (b h x))
    (hover : ∀ g x, f.pt x = f.pt (u.symm (b g (u x)))) :
    ∃ (a : G → (T ⟶ T)) (d : G → (B ⟶ B)),
      a 1 = 𝟙 T ∧ (∀ g h, a (g * h) = a h ≫ a g) ∧ (∀ g, a g ≫ f = f) ∧
      (∀ g x, u ((a g).pt x) = b g (u x)) ∧
      d 1 = 𝟙 B ∧ (∀ g h, d (g * h) = d h ≫ d g) ∧
      (∀ g, d g ≫ p = p) ∧ (∀ g, v ≫ d g = a g ≫ v) ∧ ∀ g, IsIso (d g) := by
  obtain ⟨a, ha, ham, haf, hau⟩ := ret_action_bridge f u b hc h1 hm hover
  have hap (g : G) : a g ≫ v ≫ p = v ≫ p := by
    rw [← hfac, ← Category.assoc, haf]
  obtain ⟨d, hd⟩ := ret_action_lift v p hv a ha ham hap
  exact ⟨a,d,ha,ham,haf,hau,hd⟩

#print axioms ret_action_factor
end Positive
