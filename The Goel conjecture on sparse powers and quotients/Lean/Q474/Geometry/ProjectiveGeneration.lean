import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.TensorProduct.Basic

/-! On a projective subvariety the ratios on one nonempty chart generate
the function field. We check two maps at a tensor-product valued point,
so the statement needs neither separability nor a rational point. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence
open scoped TensorProduct

namespace Q474.Geometry

private theorem field_generated_of_ext {K F ι : Type} [Field K] [Field F] [Algebra K F]
    (t : ι → F)
    (he : ∀ {R : Type} [CommRing R] (u v : F →+* R),
      (∀ a, u (algebraMap K F a) = v (algebraMap K F a)) →
      (∀ i, u (t i) = v (t i)) → u = v) :
    IntermediateField.adjoin K (Set.range t) = ⊤ := by
  let E := IntermediateField.adjoin K (Set.range t)
  let u : F →ₐ[E] F ⊗[E] F := Algebra.TensorProduct.includeLeft
  let v : F →ₐ[E] F ⊗[E] F := Algebra.TensorProduct.includeRight
  have same (z : F) (hz : z ∈ E) : u z = v z :=
    (u.commutes ⟨z, hz⟩).trans (v.commutes ⟨z, hz⟩).symm
  have h := he u.toRingHom v.toRingHom (fun a => same _ (E.algebraMap_mem a))
    (fun i => same _ (IntermediateField.subset_adjoin K _ (Set.mem_range_self i)))
  obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero : (1 : F) ≠ 0)
  apply top_unique
  intro x _
  have hx : x ⊗ₜ[E] (1 : F) = (1 : F) ⊗ₜ[E] x := DFunLike.congr_fun h x
  have hx' := congrArg (TensorProduct.map (LinearMap.id : F →ₗ[E] F) d) hx
  have heq := congrArg (TensorProduct.rid E F) hx'
  simp only [TensorProduct.map_tmul, LinearMap.id_apply, TensorProduct.rid_tmul,
    hd, one_smul, ← Algebra.algebraMap_eq_smul_one] at heq
  rw [heq]
  exact (d x).property

variable {X : Scheme.{0}} [IsIntegral X] {K ι : Type} [Field K]

theorem generic_pull_raw {R : Type} [CommRing R] (u : X.Fn →+* R) (s : X.Raw) :
    (X.ptFn.map u).hom.rawMap s = Scheme.Hom.spCoord (𝟙 (Sp R)) (u (X.atGen s)) := by
  funext x
  let w := (Sp R).ptOs x
  have h : (X.ptFn.map u).hom.pt w = X.ptFn.map (w.toRingHom.comp u) := by
    rw [← Scheme.pt.map_map]
    apply Scheme.pt.ext
    rw [Scheme.pt.hom_pt, Scheme.pt.hom_map (X.ptFn.map u),
      ← Sp.hom_pt, Sp.pt_toRingHom]
  rw [← Scheme.pt.eval_ptOs x ((X.ptFn.map u).hom.rawMap s), ← Scheme.pt.eval_pt, h, Scheme.pt.eval_map,
    Scheme.eval_ptFn, Scheme.Hom.spCoord_apply, Scheme.pt.pt_id]
  rfl

set_option maxHeartbeats 1600000 in
theorem projective_chart_generates (π : X ⟶ Sp K) (φ : X ⟶ PSpace ι)
    [Mono (prod.lift π φ)] (e : ι)
    (he : X.atGen (φ.rawMap (PSpace.X e)) ≠ 0) :
    letI := π.spFn.toAlgebra
    IntermediateField.adjoin K (Set.range fun i =>
      X.atGen (φ.rawMap (PSpace.X i)) / X.atGen (φ.rawMap (PSpace.X e))) = ⊤ := by
  let _ := π.spFn.toAlgebra
  apply field_generated_of_ext
  intro R _ u v hc ht
  let a := fun i => X.atGen (φ.rawMap (PSpace.X i))
  have cross (i j : ι) : u (a i) * v (a j) = u (a j) * v (a i) := by
    have ratio (i : ι) : u (a i) = u (a e) * v (a i / a e) := by
      have ht_i : u (a i / a e) = v (a i / a e) := ht i
      rw [← ht_i, ← map_mul, mul_div_cancel₀ _ he]
    rw [ratio i, ratio j, mul_assoc, mul_assoc, ← map_mul, ← map_mul,
      div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (a i)]
  apply X.ptFn_map_injective
  apply Scheme.pt.ext
  apply (cancel_mono (prod.lift π φ)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prod.lift_fst, Scheme.pt.hom_map, Scheme.Hom.ptFn_comp_sp,
      ← Sp.map_comp]
    exact congrArg Sp.map (RingHom.ext hc)
  · simp only [Category.assoc, prod.lift_snd]
    refine (((PSpace.hasCoords_pull_X φ).comp (X.ptFn.map u).hom).eq_iff_cross
      ((PSpace.hasCoords_pull_X φ).comp (X.ptFn.map v).hom)).mpr ?_
    intro i j
    simp only [generic_pull_raw, ← map_mul]
    exact congrArg (Scheme.Hom.spCoord (𝟙 (Sp R))) (cross i j)

end Q474.Geometry
