import Q473.Limit.Padic

/-! Scalar extension of the coordinate action on the standard lattice. -/

namespace Q473.Limit

variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
  {G : Type*} [Group G] [TopologicalSpace G] [MulAction G ↥(padicLattice p N)]
  [ContinuousSMul G ↥(padicLattice p N)]

private theorem exists_scalar_extension_action (L : Type) [Field L] [Algebra ℚ_[p] L]
    [TopologicalSpace L] [IsTopologicalRing L] [ContinuousSMul ℚ_[p] L]
    (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b) :
    ∃ τ : G →* ((N → L) ≃ₗ[L] (N → L)),
      (∀ g x a, τ g x a = ∑ b, algebraMap ℚ_[p] L (M g a b) * x b) ∧
      ∀ x, Continuous fun g => τ g x := by
  let d (b : N) : ↥(padicLattice p N) :=
    ⟨fun a => if a = b then 1 else 0, (mem_padicLattice_iff p N _).mpr (by
      intro a
      by_cases ha : a = b <;> simp [ha])⟩
  have hcont (a b : N) : Continuous (fun g => M g a b) := by
    have heq : (fun g => M g a b) = fun g : G =>
        (g • d b : ↥(padicLattice p N)).val a := by
      funext g
      rw [hact]
      simp [d, mul_ite]
    rw [heq]
    have hc : Continuous (fun g : G => g • d b) := continuous_id.smul continuous_const
    exact (continuous_apply a).comp (continuous_subtype_val.comp hc)
  let e (x : ↥(padicLattice p N)) (a : N) := algebraMap ℚ_[p] L (x.val a)
  have hed (a b : N) : e (d b) a = if a = b then 1 else 0 := by
    by_cases h : a = b <;> simp [e, d, h]
  have hext (f f' : (N → L) →ₗ[L] (N → L)) (h : ∀ b, f (e (d b)) = f' (e (d b)))
      (x : N → L) : f x = f' x := by
    have hsum : x = ∑ b, x b • e (d b) := by
      funext a
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hed, mul_ite]
    rw [hsum]
    simp only [map_sum, map_smul, h]
  let F (g : G) : (N → L) →ₗ[L] (N → L) :=
    { toFun := fun x a => ∑ b, algebraMap ℚ_[p] L (M g a b) * x b
      map_add' := by
        intro x y
        funext a
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c x
        funext a
        change (∑ b, algebraMap ℚ_[p] L (M g a b) * (c * x b)) =
          c * ∑ b, algebraMap ℚ_[p] L (M g a b) * x b
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _ }
  have he (g : G) (x : ↥(padicLattice p N)) : F g (e x) = e (g • x) := by
    funext a
    change (∑ b, algebraMap ℚ_[p] L (M g a b) * algebraMap ℚ_[p] L (x.val b)) =
      algebraMap ℚ_[p] L ((g • x : ↥(padicLattice p N)).val a)
    rw [hact, map_sum]
    exact Finset.sum_congr rfl fun b _ => (map_mul _ _ _).symm
  have h1 (x : N → L) : F 1 x = x := by
    refine hext (F 1) LinearMap.id ?_ x
    intro b
    rw [he, one_smul, LinearMap.id_apply]
  have hmul (g h : G) (x : N → L) : F (g * h) x = F g (F h x) := by
    refine hext (F (g * h)) ((F g).comp (F h)) ?_ x
    intro b
    rw [LinearMap.comp_apply, he, he, he, mul_smul]
  let τ (g : G) : (N → L) ≃ₗ[L] (N → L) :=
    { toLinearMap := F g
      invFun := F g⁻¹
      left_inv := by
        intro x
        change F g⁻¹ (F g x) = x
        rw [← hmul, inv_mul_cancel, h1]
      right_inv := by
        intro x
        change F g (F g⁻¹ x) = x
        rw [← hmul, mul_inv_cancel, h1] }
  have hτ1 : τ 1 = 1 := LinearEquiv.ext h1
  have hτmul (g h : G) : τ (g * h) = τ g * τ h := LinearEquiv.ext (hmul g h)
  refine ⟨{ toFun := τ, map_one' := hτ1, map_mul' := hτmul }, fun _ _ _ => rfl, ?_⟩
  intro x
  apply continuous_pi
  intro a
  change Continuous (fun g => ∑ b, algebraMap ℚ_[p] L (M g a b) * x b)
  exact continuous_finsetSum _ fun b _ =>
    ((continuous_algebraMap ℚ_[p] L).comp (hcont a b)).mul continuous_const

/-- A continuous action in lattice coordinates determines an action over the
algebraic closure, with continuous orbit maps for its p-adic topology. -/
theorem exists_padic_extension_action (M : G → N → N → ℚ_[p])
    (hact : ∀ (g : G) (x : ↥(padicLattice p N)) (a : N),
      (g • x : ↥(padicLattice p N)).val a = ∑ b, M g a b * x.val b) :
    ∃ τ : G →* ((N → PadicAlgCl p) ≃ₗ[PadicAlgCl p] (N → PadicAlgCl p)),
      (∀ g x a, τ g x a = ∑ b, algebraMap ℚ_[p] (PadicAlgCl p) (M g a b) * x b) ∧
      ∀ x, Continuous fun g => τ g x :=
  exists_scalar_extension_action (PadicAlgCl p) M hact

end Q473.Limit
