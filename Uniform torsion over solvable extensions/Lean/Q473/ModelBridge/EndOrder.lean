import Q473.PolarBridge.IntegralMetric
import Q473.Polar.Marking

/-! Reduction at three separates any finite subgroup of the automorphisms
of a free integral lattice. Apply this to the action on the geometric
endomorphism order. -/
namespace Q473.ModelBridge

open Q473.Polar Q473.PolarBridge

variable {M : Type} [AddCommGroup M] {n : ℕ}

private def reduceThree (e : M ≃+ (Fin n → ℤ)) : M →+ (Fin n → ZMod 3) where
  toFun x i := (e x i : ZMod 3)
  map_zero' := by ext i; simp
  map_add' := by intro x y; ext i; simp

private theorem reduceThree_ker (e : M ≃+ (Fin n → ℤ)) (x : M)
    (hx : reduceThree e x = 0) : ∃ y, x = (3 : ℕ) ^ 1 • y := by
  have hd (i : Fin n) : ((3 : ℕ) : ℤ) ∣ e x i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd (e x i) 3).mp (congrFun hx i)
  choose y hy using hd
  refine ⟨e.symm y, e.injective ?_⟩
  rw [pow_one, map_nsmul, e.apply_symm_apply]
  funext i
  rw [Pi.smul_apply, nsmul_eq_mul]
  exact hy i

/-- A fixed-rank faithful representation over the integers bounds the order
of the whole finite group, independently of its invariant metric. -/
theorem finite_linear_subgroup_card_le (H : Subgroup (M ≃ₗ[ℤ] M)) [Finite H]
    (b : Module.Basis (Fin n) ℤ M) : Nat.card H ≤ 3 ^ (n ^ 2) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : DistribMulAction H M :=
    { smul := fun a x => a.val x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun a => map_zero a.val
      smul_add := fun a x y => map_add a.val x y }
  let e := b.equivFun.toAddEquiv
  let f : H → Fin n → Fin n → ZMod 3 := fun a i => reduceThree e (a.val (b i))
  have hinj : Function.Injective f := by
    intro a c hac
    have heq : (reduceThree e).toIntLinearMap.comp a.val.toLinearMap =
        (reduceThree e).toIntLinearMap.comp c.val.toLinearMap := by
      apply b.ext
      exact fun i => congrFun hac i
    have h := polar_isometry_of_level_eq (u := 1) (by decide) (reduceThree e)
      (reduceThree_ker e) (integralNormSq H e) (integralNormSq_zero H e)
      (integralNormSq_parallelogram H e) c.val.toAddEquiv a.val.toAddEquiv
      (fun x => (integralNormSq_invariant H e a x).trans
        (integralNormSq_invariant H e c x).symm)
      (fun x => LinearMap.congr_fun heq x)
    exact Subtype.ext (LinearEquiv.ext fun x => DFunLike.congr_fun h x)
  refine (Nat.card_le_card_of_injective f hinj).trans ?_
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod, Nat.card_fin, ← pow_mul, pow_two]

/-- The geometric endomorphisms can be fixed over an extension of degree
at most three to the fourth power of the integral homology rank. -/
theorem end_action_card_le {R : Type} [Ring R] [Module.Free ℤ R] [Module.Finite ℤ R]
    {G : Type*} [Group G] {g : ℕ} (ρ : G →* (R ≃ₗ[ℤ] R)) [Finite ρ.range]
    (hR : Module.finrank ℤ R ≤ (2 * g) ^ 2) :
    Nat.card ρ.range ≤ 3 ^ ((2 * g) ^ 4) := by
  refine (finite_linear_subgroup_card_le ρ.range (Module.finBasis ℤ R)).trans ?_
  apply Nat.pow_le_pow_right (by decide : 0 < 3)
  exact (Nat.pow_le_pow_left hR 2).trans (by rw [← pow_mul])

end Q473.ModelBridge
