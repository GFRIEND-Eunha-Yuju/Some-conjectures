import Q478.FormsEnumeration
import Q478.FormsTwist

namespace Q478.Forms

/- The group B consists of pairs (σ, a : σx ⟶ x), with product
(σ, a)(τ, b) = (στ, a ∘ σ(b)). The projection need not be surjective.
A splitting is used only after finding it in the finite enumeration. -/
namespace ArrowBase

variable {Γ B : Type*} [Group Γ] [Group B] (π : B →* Γ)

abbrev fibre (σ : Γ) := {b : B // π b = σ}

def product (σ τ : Γ) (a : fibre π σ) (b : fibre π τ) : fibre π (σ * τ) :=
  ⟨a.val * b.val, by rw [map_mul, a.property, b.property]⟩

def change (h : π.ker) (a : ∀ σ, fibre π σ) (σ : Γ) : fibre π σ :=
  ⟨h.val * (a σ).val * h.val⁻¹, by
    have hh : π h.val = 1 := h.property
    rw [map_mul, map_mul, map_inv, hh, (a σ).property, one_mul, inv_one, mul_one]⟩

def splitting (z : ∀ σ, fibre π σ) (hz : ArrowCocycle (product π) z) : Γ →* B where
  toFun σ := (z σ).val
  map_one' := by
    have hm : (z (1 * 1)).val = (z 1).val * (z 1).val :=
      congrArg (fun b : fibre π (1 * 1) => b.val) (hz 1 1)
    rw [one_mul] at hm
    exact (mul_left_cancel ((mul_one (z 1).val).trans hm)).symm
  map_mul' σ τ := congrArg (fun b : fibre π (σ * τ) => b.val) (hz σ τ)

def conjugation (b : B) (h : π.ker) : π.ker :=
  ⟨b * h.val * b⁻¹, by
    have hh : π h.val = 1 := h.property
    change π _ = 1
    rw [map_mul, map_mul, map_inv, hh, mul_one, mul_inv_cancel]⟩

def action (z : ∀ σ, fibre π σ) (hz : ArrowCocycle (product π) z) :
    Γ →* MulAut π.ker where
  toFun σ := {
    toFun := conjugation π (splitting π z hz σ)
    invFun := conjugation π (splitting π z hz σ)⁻¹
    left_inv := by
      intro h
      apply Subtype.ext
      simp [conjugation, mul_assoc]
    right_inv := by
      intro h
      apply Subtype.ext
      simp [conjugation, mul_assoc]
    map_mul' := by
      intro h k
      apply Subtype.ext
      simp [conjugation, mul_assoc] }
  map_one' := by
    apply MulEquiv.ext
    intro h
    apply Subtype.ext
    change (splitting π z hz 1) * h.val * (splitting π z hz 1)⁻¹ = h.val
    rw [map_one, one_mul, inv_one, mul_one]
  map_mul' := by
    intro σ τ
    apply MulEquiv.ext
    intro h
    apply Subtype.ext
    change splitting π z hz (σ * τ) * h.val * (splitting π z hz (σ * τ))⁻¹ =
      splitting π z hz σ * (splitting π z hz τ * h.val * (splitting π z hz τ)⁻¹) *
        (splitting π z hz σ)⁻¹
    rw [map_mul, mul_inv_rev]
    simp only [mul_assoc]

def coordinates (z : ∀ σ, fibre π σ) : (∀ σ, fibre π σ) ≃ (Γ → π.ker) where
  toFun a σ := ⟨(a σ).val * (z σ).val⁻¹, by
    change π _ = 1
    rw [map_mul, map_inv, (a σ).property, (z σ).property, mul_inv_cancel]⟩
  invFun c σ := ⟨(c σ).val * (z σ).val, by
    have hc : π (c σ).val = 1 := (c σ).property
    rw [map_mul, hc, (z σ).property, one_mul]⟩
  left_inv a := by
    funext σ
    apply Subtype.ext
    change (a σ).val * (z σ).val⁻¹ * (z σ).val = (a σ).val
    rw [mul_assoc, inv_mul_cancel, mul_one]
  right_inv c := by
    funext σ
    apply Subtype.ext
    change (c σ).val * (z σ).val * (z σ).val⁻¹ = (c σ).val
    rw [mul_assoc, mul_inv_cancel, mul_one]

theorem cocycle_iff (z : ∀ σ, fibre π σ) (hz : ArrowCocycle (product π) z)
    (a : ∀ σ, fibre π σ) :
    ArrowCocycle (product π) a ↔ IsGaugeCocycle (action π z hz) (coordinates π z a) := by
  unfold ArrowCocycle IsGaugeCocycle
  apply forall_congr'
  intro σ
  apply forall_congr'
  intro τ
  refine Iff.trans Subtype.ext_iff (Iff.trans ?_ Subtype.ext_iff.symm)
  change (a (σ * τ)).val = (a σ).val * (a τ).val ↔
    (a (σ * τ)).val * (splitting π z hz (σ * τ))⁻¹ =
    ((a σ).val * (z σ).val⁻¹) *
      ((z σ).val * ((a τ).val * (z τ).val⁻¹) * (z σ).val⁻¹)
  rw [map_mul, mul_inv_rev]
  change _ ↔ (a (σ * τ)).val * ((z τ).val⁻¹ * (z σ).val⁻¹) = _
  simp only [mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc (a σ).val (a τ).val, mul_right_cancel_iff]

theorem change_coordinates (z : ∀ σ, fibre π σ) (hz : ArrowCocycle (product π) z)
    (h : π.ker) (a : ∀ σ, fibre π σ) :
    coordinates π z (change π h a) =
      gaugeTransform (action π z hz) h (coordinates π z a) := by
  funext σ
  apply Subtype.ext
  change h.val * (a σ).val * h.val⁻¹ * (z σ).val⁻¹ =
    h.val * ((a σ).val * (z σ).val⁻¹) * ((z σ).val * h.val * (z σ).val⁻¹)⁻¹
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- A finite search either rules out every family or supplies a base
for all orbit comparisons. -/
theorem search_cases [Fintype Γ] [DecidableEq Γ] [∀ σ, Fintype (fibre π σ)]
    [∀ σ, DecidableEq (fibre π σ)] :
    (∀ a, ¬ ArrowCocycle (product π) a) ∨
    ∃ z ∈ enumerateCocycles (product π), ∃ hz : ArrowCocycle (product π) z,
      ∀ a b, (∃ h, change π h a = b) ↔
        ∃ h, gaugeTransform (action π z hz) h (coordinates π z a) = coordinates π z b := by
  by_cases h : (enumerateCocycles (product π)).Nonempty
  · obtain ⟨z, hm⟩ := h
    have hz := (mem_enumerateCocycles (product π) z).mp hm
    refine Or.inr ⟨z, hm, hz, ?_⟩
    intro a b
    apply exists_congr
    intro k
    rw [← change_coordinates, (coordinates π z).injective.eq_iff]
  · exact Or.inl fun a ha => h ⟨a, (mem_enumerateCocycles (product π) a).mpr ha⟩

end ArrowBase
end Q478.Forms



