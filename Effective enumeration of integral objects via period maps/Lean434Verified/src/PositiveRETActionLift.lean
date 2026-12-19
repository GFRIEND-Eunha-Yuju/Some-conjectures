import PositiveProperFactor
import IntegralFill

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
namespace Positive
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

variable {T B N : SchFT ℂ} {G : Type} [Group G]

private theorem ret_action_one (v : T ⟶ B) (p : B ⟶ N) [IsFinite p.hom]
    (hv : IntegralLLP v.hom) (a : T ⟶ T) (ha : a ≫ v ≫ p = v ≫ p) :
    ∃! b : B ⟶ B, v ≫ b = a ≫ v ∧ b ≫ p = p := by
  have sq : (a.hom ≫ v.hom) ≫ p.hom = v.hom ≫ p.hom := by
    rw [Category.assoc]
    exact congrArg SFT.Hom.hom ha
  obtain ⟨b, ⟨hb,hp⟩, hu⟩ := Bridge434.integral_fill hv (i := p.hom)
    (a.hom ≫ v.hom) p.hom sq
  have hbase : b ≫ B.π = B.π := by
    rw [← p.over, ← Category.assoc, hp]
  refine ⟨⟨b,hbase⟩, ⟨SFT.Hom.ext hb, SFT.Hom.ext hp⟩, ?_⟩
  rintro c ⟨hc,he⟩
  exact SFT.Hom.ext (hu c.hom ⟨congrArg SFT.Hom.hom hc, congrArg SFT.Hom.hom he⟩)

theorem ret_action_lift (v : T ⟶ B) (p : B ⟶ N) [IsFinite p.hom]
    (hv : IntegralLLP v.hom) (a : G → (T ⟶ T)) (h1 : a 1 = 𝟙 T)
    (hm : ∀ g h, a (g * h) = a h ≫ a g) (hover : ∀ g, a g ≫ v ≫ p = v ≫ p) :
    ∃ b : G → (B ⟶ B), b 1 = 𝟙 B ∧ (∀ g h, b (g * h) = b h ≫ b g) ∧
      (∀ g, b g ≫ p = p) ∧ (∀ g, v ≫ b g = a g ≫ v) ∧ ∀ g, IsIso (b g) := by
  choose b hb using fun g => (ret_action_one v p hv (a g) (hover g)).exists
  have he (g : G) := (hb g).1
  have hp (g : G) := (hb g).2
  have hunit : b 1 = 𝟙 B := by
    apply (ret_action_one v p hv (a 1) (hover 1)).unique (hb 1)
    simp [h1]
  have hmul (g h : G) : b (g * h) = b h ≫ b g := by
    apply (ret_action_one v p hv (a (g * h)) (hover (g * h))).unique (hb _)
    constructor
    · rw [← Category.assoc, he, Category.assoc, he, hm, Category.assoc]
    · rw [Category.assoc, hp, hp]
  refine ⟨b,hunit,hmul,hp,he,fun g => ⟨⟨b g⁻¹, ?_, ?_⟩⟩⟩
  · rw [← hmul, inv_mul_cancel, hunit]
  · rw [← hmul, mul_inv_cancel, hunit]

#print axioms ret_action_lift
end Positive

