import Mathlib

namespace Q478.Hodge

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]

/-- Pointwise linear algebra of periods.tex. The grading and degree operator
come from the Hodge decomposition. Only spanning by finite sums is needed. -/
structure HodgeGrading (K E : Type*) [Field K] [AddCommGroup E] [Module K E] where
  piece : ℤ → Submodule K E
  degree : E →ₗ[K] E
  homogeneous : ∀ p x, x ∈ piece p → degree x = (p : K) • x
  decompose : ∀ x : E, ∃ (s : Finset ℤ) (v : ℤ → E),
    (∀ p ∈ s, v p ∈ piece p) ∧ x = ∑ p ∈ s, v p

namespace HodgeGrading

variable (D : HodgeGrading K E)

theorem ext_on_pieces {f g : E →ₗ[K] E}
    (h : ∀ p x, x ∈ D.piece p → f x = g x) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨s, v, hv, rfl⟩ := D.decompose x
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun p hp => h p _ (hv p hp)

def centralizer (H : Set (E →ₗ[K] E)) : Set (E →ₗ[K] E) :=
  {T | ∀ h ∈ H, T.comp h = h.comp T}

variable {H : Set (E →ₗ[K] E)}

theorem degree_mem (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p) :
    D.degree ∈ centralizer H := by
  intro h hh
  apply D.ext_on_pieces
  intro p x hx
  simp only [LinearMap.comp_apply, D.homogeneous p _ (preserves h hh p x hx),
    D.homogeneous p x hx, map_smul]

def induced (H : Set (E →ₗ[K] E)) (A : E →ₗ[K] E) :
    centralizer H → (E →ₗ[K] E) :=
  fun T => A.comp T.val - T.val.comp A

theorem recover {A : E →ₗ[K] E}
    (lowers : ∀ p x, x ∈ D.piece p → A x ∈ D.piece (p - 1)) :
    A.comp D.degree - D.degree.comp A = A := by
  apply D.ext_on_pieces
  intro p x hx
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, D.homogeneous p x hx,
    D.homogeneous (p - 1) _ (lowers p x hx), map_smul, Int.cast_sub, Int.cast_one]
  rw [← sub_smul, sub_sub_cancel, one_smul]

theorem kernel_iff {A : E →ₗ[K] E}
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)
    (lowers : ∀ p x, x ∈ D.piece p → A x ∈ D.piece (p - 1)) :
    induced H A = 0 ↔ A = 0 := by
  constructor
  · intro h
    exact (D.recover lowers).symm.trans (congrFun h ⟨D.degree, D.degree_mem preserves⟩)
  · rintro rfl
    funext T
    simp [induced]

/-- Apply to the tangent space at an immersive point of the original lift. -/
theorem immersion {V : Type*} (A : V → E →ₗ[K] E)
    (preserves : ∀ h ∈ H, ∀ p x, x ∈ D.piece p → h x ∈ D.piece p)
    (lowers : ∀ v p x, x ∈ D.piece p → A v x ∈ D.piece (p - 1))
    (inj : Function.Injective A) : Function.Injective (fun v => induced H (A v)) := by
  intro u v huv
  apply inj
  exact (D.recover (lowers u)).symm.trans
    ((congrFun huv ⟨D.degree, D.degree_mem preserves⟩).trans (D.recover (lowers v)))

end HodgeGrading
end Q478.Hodge
