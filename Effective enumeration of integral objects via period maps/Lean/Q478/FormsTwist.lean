import Mathlib

/-! Group-valued form of the change of descent data in descent.tex.
The identification of geometric arrows with group elements is separate. -/

namespace Q478.Forms

variable {Γ G : Type*} [Group Γ] [Group G] (ρ : Γ →* MulAut G)

def IsGaugeCocycle (a : Γ → G) : Prop :=
  ∀ σ τ, a (σ * τ) = a σ * ρ σ (a τ)

def gaugeTransform (h : G) (a : Γ → G) (σ : Γ) : G :=
  h * a σ * (ρ σ h)⁻¹

theorem gaugeTransform_preserves {a : Γ → G} (h : G)
    (ha : IsGaugeCocycle ρ a) : IsGaugeCocycle ρ (gaugeTransform ρ h a) := by
  intro σ τ
  unfold gaugeTransform
  rw [ha σ τ, map_mul ρ]
  change h * (a σ * ρ σ (a τ)) * (ρ σ (ρ τ h))⁻¹ =
    h * a σ * (ρ σ h)⁻¹ * ρ σ (h * a τ * (ρ τ h)⁻¹)
  simp only [map_mul, map_inv, mul_assoc, inv_mul_cancel_left]

@[simp] theorem gaugeTransform_one (a : Γ → G) : gaugeTransform ρ 1 a = a := by
  funext σ
  simp [gaugeTransform]

theorem gaugeTransform_mul (h k : G) (a : Γ → G) :
    gaugeTransform ρ (h * k) a = gaugeTransform ρ h (gaugeTransform ρ k a) := by
  funext σ
  simp only [gaugeTransform, map_mul, mul_inv_rev, mul_assoc]

theorem gaugeTransform_iff (h : G) (a : Γ → G) :
    IsGaugeCocycle ρ (gaugeTransform ρ h a) ↔ IsGaugeCocycle ρ a := by
  refine ⟨fun ha => ?_, gaugeTransform_preserves ρ h⟩
  simpa only [← gaugeTransform_mul, inv_mul_cancel, gaugeTransform_one] using
    gaugeTransform_preserves ρ h⁻¹ ha

end Q478.Forms
