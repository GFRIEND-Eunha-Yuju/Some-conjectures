import OAI.NumberTheory.Transcendence.Arith.Galois

open OAI.NumberTheory.Transcendence

namespace Q478.External

theorem affine_fixed_iff (M : IntermediateField ℚ ℂ) [NumberField M]
    {A : Type*} [Ring A] (φ : A →+* qbar) :
    (∀ σ : GK M, ∀ a, σ.val (φ a) = φ a) ↔
      ∃! ψ : A →+* M, ∀ a, (ψ a : ℂ) = (φ a : ℂ) := by
  constructor
  · intro h
    have hm (a : A) : (φ a : ℂ) ∈ M := by
      rw [← forall_GK_apply_eq_iff]
      exact fun σ hσ => h ⟨σ, hσ⟩ a
    let ψ : A →+* M :=
      { toFun := fun a => ⟨(φ a : ℂ), hm a⟩
        map_one' := Subtype.ext (congrArg (fun x : qbar => (x : ℂ)) (map_one φ))
        map_mul' := fun a b =>
          Subtype.ext (congrArg (fun x : qbar => (x : ℂ)) (map_mul φ a b))
        map_zero' := Subtype.ext (congrArg (fun x : qbar => (x : ℂ)) (map_zero φ))
        map_add' := fun a b =>
          Subtype.ext (congrArg (fun x : qbar => (x : ℂ)) (map_add φ a b)) }
    exact ⟨ψ, fun _ => rfl, fun χ hχ => RingHom.ext fun a => Subtype.ext (hχ a)⟩
  · rintro ⟨ψ, hψ, _⟩ σ a
    apply (mem_GK M).mp σ.property (φ a)
    rw [← hψ a]
    exact (ψ a).property

#print axioms affine_fixed_iff

section
variable {M : IntermediateField ℚ ℂ} {A B : Type*} [Ring A] [Ring B]

theorem affine_descent_unique {φ : A →+* qbar} {ψ χ : A →+* M}
    (hψ : ∀ a, (ψ a : ℂ) = (φ a : ℂ)) (hχ : ∀ a, (χ a : ℂ) = (φ a : ℂ)) :
    ψ = χ :=
  RingHom.ext fun a => Subtype.ext ((hψ a).trans (hχ a).symm)

theorem affine_descent_comp {φ : A →+* qbar} {ψ : A →+* M} {χ : B →+* M}
    (f : B →+* A) (hψ : ∀ a, (ψ a : ℂ) = (φ a : ℂ))
    (hχ : ∀ b, (χ b : ℂ) = ((φ.comp f) b : ℂ)) :
    χ = ψ.comp f :=
  affine_descent_unique (φ := φ.comp f) hχ (fun b => hψ (f b))

variable [NumberField M]

noncomputable def affineDescend (φ : A →+* qbar)
    (h : ∀ σ : GK M, ∀ a, σ.val (φ a) = φ a) : A →+* M :=
  ((affine_fixed_iff M φ).mp h).exists.choose

@[simp] theorem affineDescend_apply (φ : A →+* qbar)
    (h : ∀ σ : GK M, ∀ a, σ.val (φ a) = φ a) (a : A) :
    (affineDescend φ h a : ℂ) = (φ a : ℂ) :=
  ((affine_fixed_iff M φ).mp h).exists.choose_spec a

theorem affineDescend_comp (φ : A →+* qbar)
    (h : ∀ σ : GK M, ∀ a, σ.val (φ a) = φ a) (f : B →+* A) :
    affineDescend (φ.comp f) (M := M) (fun σ b => h σ (f b)) =
      (affineDescend φ h).comp f :=
  affine_descent_comp (φ := φ) f (affineDescend_apply φ h)
    (affineDescend_apply (φ.comp f) (M := M) (fun σ b => h σ (f b)))

#print axioms affine_descent_unique
#print axioms affine_descent_comp
#print axioms affineDescend_comp
end
end Q478.External
