import TestHigher52

/-! Recover a split frame from a divided Plücker coordinate, without
inverting the common divisor in the local ring. -/
noncomputable section
open Function Module OAI.NumberTheory.Transcendence
open scoped Matrix
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {R A V : Type} [CommRing R] [CommRing A] [AddCommGroup V] [Module R V]
    {r : ℕ} {σ : R →+* A}

/-- A pure determinant coordinate on the ambient wedge. -/
def minor (ℓ : Fin r → Dual R V) : Dual R (Wedge R r V) :=
  (exteriorPower.pairingDual R V r (exteriorPower.ιMulti R r ℓ)).comp
    (Wedge.equiv R V r).toLinearMap

lemma minor_eval (ℓ : Fin r → Dual R V) (v : Fin r → V) :
    minor ℓ (Wedge.wedge R r v) = (Matrix.of fun i j ↦ ℓ j (v i)).det := by
  simp only [minor,LinearMap.comp_apply,LinearEquiv.coe_coe,Wedge.equiv_wedge,
    exteriorPower.pairingDual_ιMulti_ιMulti]

/-- Unit on an arbitrary covector implies unit on a single determinant,
not merely on a linear combination. -/
theorem unit_minor [Free R V] [Module.Finite R V] [IsLocalRing A]
    (q : Dual R (Wedge R r V) →ₛₗ[σ] A) (hq : ∃ w, IsUnit (q w)) :
    ∃ ℓ : Fin r → Dual R V, IsUnit (q (minor ℓ)) := by
  obtain ⟨w,hw⟩ := hq
  let e := Wedge.equiv R V r
  obtain ⟨a,ha⟩ := (exteriorPower.bijective_pairingDual R V r).surjective (w.comp e.symm.toLinearMap)
  let p : Wedge R r (Dual R V) →ₗ[R] Dual R (Wedge R r V) :=
    (e.toLinearMap.lcomp R R).comp ((exteriorPower.pairingDual R V r).comp
      (Wedge.equiv R (Dual R V) r).toLinearMap)
  have he : p ((Wedge.equiv R (Dual R V) r).symm a) = w := by
    ext x
    simp [p,ha,e]
  by_contra! hn
  have hm (z : Wedge R r (Dual R V)) : q (p z) ∈ IsLocalRing.maximalIdeal A := by
    induction z using Wedge.induction with
    | zero => rw [map_zero,map_zero]; exact Ideal.zero_mem _
    | ι v => exact hn v
    | add x y hx hy => rw [map_add,map_add]; exact Ideal.add_mem _ hx hy
    | smul c x hx => rw [map_smul,LinearMap.map_smulₛₗ]; exact Ideal.mul_mem_left _ _ hx
  exact (show ¬IsUnit (q w) by rw [← he]; exact hm _) hw

variable [IsDomain A]
/-- Cramer in the local ring. The columns are independent even mod the
maximal ideal. The determinant identity is for every tuple, not just a pivot. -/
theorem split_minor (q : Dual R (Wedge R r V) →ₛₗ[σ] A)
    (v : Fin r → V) (c : A) (hc : c ≠ 0)
    (he : ∀ ℓ : Fin r → Dual R V, c * q (minor ℓ) =
      (Matrix.of fun i j ↦ σ (ℓ j (v i))).det)
    (ℓ : Fin r → Dual R V) (hd : IsUnit (q (minor ℓ))) :
    ∃ F : Fin r → (Dual R V →ₛₗ[σ] A),
      (∀ i j, F i (ℓ j) = if i = j then 1 else 0) ∧
      (∀ x : Dual R V, (∀ j, x (v j) = 0) → ∀ i, F i x = 0) ∧
      ∀ g : Fin r → Dual R V, q (minor g) = q (minor ℓ) * (Matrix.of fun i j ↦ F i (g j)).det := by
  let d := q (minor ℓ)
  let M := Matrix.of fun i j ↦ σ (ℓ j (v i))
  let col (x : Dual R V) := fun i ↦ σ (x (v i))
  have hM : M.det = c * d := (he ℓ).symm
  have hn : M.det ≠ 0 := hM ▸ mul_ne_zero hc hd.ne_zero
  obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hd
  let f (i : Fin r) (x : Dual R V) := b * q (minor (update ℓ i x))
  have hcr (i : Fin r) (x : Dual R V) : M.det * f i x = M.cramer (col x) i := by
    rw [Matrix.cramer_apply]
    have eq : M.updateCol i (col x) = Matrix.of fun k j ↦ σ (update ℓ i x j (v k)) := by
      ext k j
      by_cases h : j = i
      · subst j; simp [col]
      · simp [h,M]
    rw [eq,← he (update ℓ i x),hM]
    dsimp only [f,d]
    rw [← mul_assoc, mul_assoc c _ b,hb,mul_one]
  let F : Fin r → (Dual R V →ₛₗ[σ] A) := fun i ↦ {
    toFun := f i
    map_add' := by
      intro x y
      apply mul_left_cancel₀ hn
      have h : col (x+y) = col x + col y := by ext k; simp [col]
      rw [mul_add,hcr,hcr,hcr,h,map_add,Pi.add_apply]
    map_smul' := by
      intro a x
      apply mul_left_cancel₀ hn
      have h : col (a • x) = σ a • col x := by ext k; simp [col]
      change M.det * f i (a • x) = M.det * (σ a * f i x)
      rw [mul_left_comm M.det (σ a),hcr,hcr,h,map_smul,Pi.smul_apply,smul_eq_mul] }
  refine ⟨F,?_,?_,?_⟩
  · intro i j
    apply mul_left_cancel₀ hn
    change M.det * f i _ = _
    rw [hcr,Matrix.cramer_row_self M (col (ℓ j)) j (fun _ ↦ rfl)]
    simp [Pi.single_apply]
  · intro x hx i
    apply mul_left_cancel₀ hn
    change M.det * f i _ = _
    have hz : col x = 0 := funext fun k ↦ by simp [col,hx]
    rw [hcr,hz,map_zero,mul_zero,Pi.zero_apply]
  · intro g
    let P := Matrix.of fun i j ↦ F i (g j)
    have hm : M * P = Matrix.of fun i j ↦ σ (g j (v i)) := by
      ext i j
      have hc' : M.det • (fun k ↦ P k j) = M.cramer (col (g j)) :=
        funext fun k ↦ hcr k (g j)
      apply mul_left_cancel₀ hn
      change M.det • (M *ᵥ (fun k ↦ P k j)) i = (M.det • col (g j)) i
      rw [← Pi.smul_apply,← Matrix.mulVec_smul,hc',Matrix.mulVec_cramer]
    apply mul_left_cancel₀ hc
    rw [he,← hm,Matrix.det_mul,hM,mul_assoc]

#print axioms unit_minor
#print axioms split_minor
end Positive.Active.Deng.Higher52
end
