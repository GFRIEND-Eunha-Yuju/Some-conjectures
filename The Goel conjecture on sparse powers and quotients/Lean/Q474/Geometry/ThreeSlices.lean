import Q474.PolynomialTuple
import Q474.Geometry.StandardGraph
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.EffectiveVojta
namespace Q474.Geometry
variable {K : Type} [Field K] {X : Scheme.{0}} {π : X ⟶ Sp K}
  {n m l a : ℕ} {e : ProjectiveEmbedding π}

theorem slice_tuple (j : Fin e.n) {z : e.ι → X.Raw} (hz : PSpace.HasCoords e.j z)
    (r : Fin n → X.Raw) (i : Fin n) (f : Fin n → e.ι) (b : X.Raw)
    (hi : f i = e.index j) (hf : ∀ k, z (f k) = b * r k) :
    PolynomialTuple (e.patch j) r (fun k => MvPolynomial.X (e.index.symm (f k))) := by
  intro F _ _ x _ hx
  have h : e.Rep x ((fun t => x.eval (z t)) ∘ e.index) :=
    ProjectiveEmbedding.rep_comp (hz.rep x)
  have he := (h.mem_patch_iff j).mp hx
  simp only [Function.comp_apply,← hi,hf,map_mul] at he
  have hb := isUnit_of_mul_isUnit_left he
  have hr := isUnit_of_mul_isUnit_right he
  refine ⟨hr.unit⁻¹,fun k => ?_⟩
  have eq := h.mul_patch_ev hx (e.index.symm (f k))
  simp only [Function.comp_apply,Equiv.apply_symm_apply,← hi,hf,map_mul,mul_assoc] at eq
  change MvPolynomial.eval₂ (algebraMap K F) (show Fin e.n → F from (e.patch j).ev x)
    (MvPolynomial.X (e.index.symm (f k))) = _
  rw [MvPolynomial.eval₂_X,Units.val_inv_eq_inv_val,IsUnit.unit_spec]
  apply mul_left_cancel₀ hr.ne_zero
  rw [← mul_assoc,mul_inv_cancel₀ hr.ne_zero,one_mul]
  exact mul_left_cancel₀ hb.ne_zero eq

set_option maxHeartbeats 1500000 in
theorem three_slices (j : Fin e.n) (q : Fin a → X.Raw) (r : Fin n → X.Raw)
    (u : Fin m → X.Raw) (w : Fin l → X.Raw)
    (ρ : e.ι ≃ (((Fin a × Fin n) × Fin m) × Fin l))
    (hz : PSpace.HasCoords e.j (fun i =>
      q (ρ i).1.1.1 * r (ρ i).1.1.2 * u (ρ i).1.2 * w (ρ i).2)) :
    ∃ b c v, PolynomialTuple (e.patch j) r b ∧ PolynomialTuple (e.patch j) u c ∧
      PolynomialTuple (e.patch j) w v := by
  let t := ρ (e.index j)
  refine ⟨_,_,_,slice_tuple j hz r t.1.1.2 (fun i => ρ.symm (((t.1.1.1,i),t.1.2),t.2))
    (q t.1.1.1 * u t.1.2 * w t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j hz u t.1.2 (fun i => ρ.symm ((t.1.1,i),t.2))
    (q t.1.1.1 * r t.1.1.2 * w t.2) (ρ.symm_apply_apply _) ?_,
    slice_tuple j hz w t.2 (fun i => ρ.symm (t.1,i))
    (q t.1.1.1 * r t.1.1.2 * u t.1.2) (ρ.symm_apply_apply _) ?_⟩
  all_goals intro k; simp only [Equiv.apply_symm_apply]; try ring

end Q474.Geometry
