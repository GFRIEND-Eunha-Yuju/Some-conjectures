import Mathlib

/-!
# Q476. Simultaneous lifting in two graded pieces

In the coordinate ring, D is multiplication by the chosen coordinate power
and the family M consists of multiplication by all the coordinate powers.
Taking the quotient by the range of D tests divisibility inside these pieces.
-/

namespace Q476.GeomKernel

variable {K V W : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- The target of the simultaneous quotient map has this exact dimension. -/
theorem finrank_quotient_product (J : Type*) [Fintype J]
    (D : V →ₗ[K] W) (hD : Function.Injective D) :
    Module.finrank K (J → (W ⧸ LinearMap.range D)) =
      Fintype.card J * (Module.finrank K W - Module.finrank K V) := by
  have rank := (LinearMap.range D).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hD] at rank
  have quotient : Module.finrank K (W ⧸ LinearMap.range D) =
      Module.finrank K W - Module.finrank K V := by omega
  calc
    _ = ∑ _j : J, Module.finrank K (W ⧸ LinearMap.range D) :=
      Module.finrank_pi_fintype K (M := fun _ : J => W ⧸ LinearMap.range D)
    _ = _ := by simp [quotient, nsmul_eq_mul]

variable {J : Type*} [Fintype J]

/-- A single nonzero vector satisfies the lifting conditions at every index. -/
theorem exists_simultaneous_lift (D : V →ₗ[K] W) (M : J → V →ₗ[K] W)
    (hD : Function.Injective D)
    (hdim : Fintype.card J * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ ∃ w : J → V, ∀ j, D (w j) = M j v := by
  classical
  let test : V →ₗ[K] (J → (W ⧸ LinearMap.range D)) :=
    LinearMap.pi fun j => (LinearMap.range D).mkQ.comp (M j)
  have smaller : Module.finrank K (J → (W ⧸ LinearMap.range D)) < Module.finrank K V := by
    rw [finrank_quotient_product J D hD]
    exact hdim
  have nontrivial : LinearMap.ker test ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (f := test) smaller
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff (LinearMap.ker test)).mp nontrivial
  have vanishes : test v = 0 := LinearMap.mem_ker.mp hv
  have lifts : ∀ j, ∃ u : V, D u = M j v := by
    intro j
    have component : (LinearMap.range D).mkQ (M j v) = 0 := congrFun vanishes j
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at component
    exact LinearMap.mem_range.mp component
  choose w hw using lifts
  exact ⟨v, hv0, w, hw⟩

/-- At the distinguished coordinate the lift is the original nonzero vector. -/
theorem exists_simultaneous_lift_at (D : V →ₗ[K] W) (M : J → V →ₗ[K] W)
    (hD : Function.Injective D)
    (hdim : Fintype.card J * (Module.finrank K W - Module.finrank K V) <
      Module.finrank K V) (j₀ : J) (hzero : D = M j₀) :
    ∃ v : V, v ≠ 0 ∧ ∃ w : J → V, w j₀ = v ∧ ∀ j, D (w j) = M j v := by
  obtain ⟨v, hv, w, hw⟩ := exists_simultaneous_lift D M hD hdim
  refine ⟨v, hv, w, hD ?_, hw⟩
  exact (hw j₀).trans (congrArg (fun f : V →ₗ[K] W => f v) hzero.symm)

end Q476.GeomKernel
