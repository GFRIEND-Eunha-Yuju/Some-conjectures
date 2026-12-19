import OAI.NumberTheory.Transcendence.Arith.Galois
import Mathlib

open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence

namespace Bridge434.Cech
set_option maxHeartbeats 2800000
set_option synthInstance.maxSize 1500
set_option backward.isDefEq.respectTransparency false

theorem galois_match_field (M : IntermediateField ℚ ℂ) [NumberField M]
    {Ω : Type} [Field Ω] (i j : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of qbar))
    (h : i ≫ Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) =
      j ≫ Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom)) :
    ∃ σ : GK M, j = i ≫ Spec.map (CommRingCat.ofHom σ.val.toRingHom) := by
  let f : qbar →+* Ω := (Spec.preimage i).hom
  let g : qbar →+* Ω := (Spec.preimage j).hom
  letI : Algebra ℚ Ω := (f.comp (algebraMap ℚ qbar)).toAlgebra
  letI : Algebra qbar Ω := f.toAlgebra
  letI : IsScalarTower ℚ qbar Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let gQ : qbar →ₐ[ℚ] Ω :=
    { g with
      commutes' := fun x => DFunLike.congr_fun
        (Subsingleton.elim (g.comp (algebraMap ℚ qbar)) (algebraMap ℚ Ω)) x }
  let e := Normal.algHomEquivAut (F := ℚ) (E := qbar) (K₁ := Ω)
  let σ : GQ := e gQ
  have he (x : qbar) : f (σ x) = g x :=
    DFunLike.congr_fun (e.symm_apply_apply gQ) x
  have hi : Spec.map (CommRingCat.ofHom f) = i := Spec.map_preimage _
  have hj : Spec.map (CommRingCat.ofHom g) = j := Spec.map_preimage _
  rw [← hi, ← hj, ← Spec.map_comp, ← Spec.map_comp] at h
  have hb := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective h)
  have hs : σ ∈ GK M := by
    apply (mem_GK M).mpr
    intro x hx
    apply f.injective
    rw [he]
    exact congrArg (fun k : CommRingCat.of M ⟶ CommRingCat.of Ω =>
      k.hom (⟨x.val, hx⟩ : M)) hb.symm
  refine ⟨⟨σ, hs⟩, ?_⟩
  rw [← hi, ← hj, ← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact (he x).symm

theorem galois_match_base (M : IntermediateField ℚ ℂ) [NumberField M] (σ : GK M) :
    Spec.map (CommRingCat.ofHom σ.val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) =
    Spec.map (CommRingCat.ofHom (IntermediateField.inclusion (nf_le_qbar M)).toRingHom) := by
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext x
  exact congrArg (fun z : qbar => (z : ℂ)) ((mem_GK M).mp σ.property (IntermediateField.inclusion (nf_le_qbar M) x) x.property)

#print axioms galois_match_field
#print axioms galois_match_base
end Bridge434.Cech





