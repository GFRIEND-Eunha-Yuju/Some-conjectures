import PositiveRETActionLift

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G]

theorem ret_action_ring {B N : Scheme.{0}} (p : B ⟶ N) (b : G → (B ⟶ B))
    (h1 : b 1 = 𝟙 B) (hm : ∀ g h, b (g * h) = b h ≫ b g)
    (hp : ∀ g, b g ≫ p = p) :
    letI := p.appTop.hom.toAlgebra
    ∃ σ : G →* (Γ(B, ⊤) ≃ₐ[Γ(N, ⊤)] Γ(B, ⊤)),
      ∀ g x, σ g x = (b g⁻¹).appTop x := by
  letI := p.appTop.hom.toAlgebra
  have one (x : Γ(B, ⊤)) : (b 1).appTop x = x := by
    rw [h1,Scheme.Hom.id_appTop]
    rfl
  have mul (g h : G) (x : Γ(B, ⊤)) :
      (b (g * h)).appTop x = (b h).appTop ((b g).appTop x) := by
    rw [hm,Scheme.Hom.comp_appTop]
    rfl
  let e (g : G) : Γ(B, ⊤) ≃ₐ[Γ(N, ⊤)] Γ(B, ⊤) :=
    { toFun := (b g⁻¹).appTop.hom
      invFun := (b g).appTop.hom
      left_inv := by
        intro x
        change (b g).appTop ((b g⁻¹).appTop x) = x
        rw [← mul,inv_mul_cancel,one]
      right_inv := by
        intro x
        change (b g⁻¹).appTop ((b g).appTop x) = x
        rw [← mul,mul_inv_cancel,one]
      map_mul' := map_mul (b g⁻¹).appTop.hom
      map_add' := map_add (b g⁻¹).appTop.hom
      commutes' := by
        intro x
        have h := congrArg (fun f : B ⟶ N => f.appTop) (hp g⁻¹)
        rw [Scheme.Hom.comp_appTop] at h
        exact ConcreteCategory.congr_hom h x }
  refine ⟨{ toFun := e, map_one' := ?_, map_mul' := ?_ },fun _ _ => rfl⟩
  · apply AlgEquiv.ext
    intro x
    change (b (1 : G)⁻¹).appTop x = x
    rw [inv_one,one]
  · intro g h
    apply AlgEquiv.ext
    intro x
    change (b (g * h)⁻¹).appTop x = (b g⁻¹).appTop ((b h⁻¹).appTop x)
    rw [mul_inv_rev,mul]

theorem ret_action_ring_sft {B N : SchFT ℂ} (p : B ⟶ N) (b : G → (B ⟶ B))
    (h1 : b 1 = 𝟙 B) (hm : ∀ g h, b (g * h) = b h ≫ b g)
    (hp : ∀ g, b g ≫ p = p) :
    letI := p.hom.appTop.hom.toAlgebra
    ∃ σ : G →* (Γ(B.X, ⊤) ≃ₐ[Γ(N.X, ⊤)] Γ(B.X, ⊤)),
      ∀ g x, σ g x = (b g⁻¹).hom.appTop x :=
  ret_action_ring p.hom (fun g => (b g).hom) (congrArg SFT.Hom.hom h1)
    (fun g h => congrArg SFT.Hom.hom (hm g h)) (fun g => congrArg SFT.Hom.hom (hp g))

#print axioms ret_action_ring
#print axioms ret_action_ring_sft
end Positive
