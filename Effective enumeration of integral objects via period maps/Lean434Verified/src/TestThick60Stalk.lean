import TestPower60Quotient
import OAI.NumberTheory.Transcendence.Geo.Ideal.Point
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! The kernel on a stalk after pulling back along an actual closed fibre square.
No flatness assumption: the calculation uses only tensor right exactness. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open AlgebraicGeometry.Scheme.IdealSheafData
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 450000

/-- Kernel of extension of scalars along a surjection, for any module.
Use the universal property to test zero in the tensor product with the quotient. -/
theorem bc_zero_iff {R S D E : Type} [CommRing R] [CommRing S] [AddCommGroup D]
    [Module R D] [AddCommGroup E] [Module S E] {σ : R →+* S} (hσ : Surjective σ)
    (u : D →ₛₗ[σ] E) (hu : IsBC σ u) (m : D) :
    u m = 0 ↔ m ∈ RingHom.ker σ • (⊤ : Submodule R D) := by
  constructor
  · intro hm
    let e := RingHom.quotientKerEquivOfSurjective hσ
    let τ := e.symm.toRingHom
    have he : algebraMap R (R ⧸ RingHom.ker σ) = τ.comp σ := by
      apply RingHom.ext
      intro r
      exact (e.symm_apply_apply (Ideal.Quotient.mk _ r)).symm
    have ht : IsBC (τ.comp σ) (TensorProduct.mk R (R ⧸ RingHom.ker σ) D 1) :=
      (IsBC.tensor R (R ⧸ RingHom.ker σ) D).congr he (fun _ ↦ rfl)
    obtain ⟨v, hv⟩ := hu.exists_liftₛₗ τ ht.linearMap
    rw [← LinearMap.ker_tensorProductMk D, LinearMap.mem_ker]
    exact (hv m).symm.trans ((congrArg v hm).trans (map_zero v))
  · have le : RingHom.ker σ • (⊤ : Submodule R D) ≤ LinearMap.ker u := by
      refine Submodule.smul_le.mpr fun r hr d _ ↦ ?_
      rw [LinearMap.mem_ker, u.map_smulₛₗ, RingHom.mem_ker.mp hr, zero_smul]
    exact fun h ↦ le h

variable {A : Type} [CommRing A] {Z Y : Scheme.{0}} (f : Z ⟶ Sp A)
    (M : ModSh.{0,0,0} Z.𝒪) (J : Ideal A)

lemma multiples_stalk (x : Z) :
    multiples f M J x = J.map (f.spStalk x) • (⊤ : Submodule (Z.𝒪 x) (M x)) := by
  apply le_antisymm
  · rw [multiples, ModSh.Sub.iSup_stalk]
    refine iSup_le fun s m hm ↦ ?_
    obtain ⟨a, rfl⟩ := hm
    exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem (f.spStalk x) s.property)
      (Submodule.mem_top (x := a))
  · have h : J.map (f.spStalk x) ≤ (multiples f M J x).colon Set.univ := by
      refine Ideal.map_le_iff_le_comap.mpr fun s hs ↦ Submodule.mem_colon.mpr fun a _ ↦ ?_
      have inc : (M.smulEnd (f.spSections s)).range ≤ multiples f M J :=
        le_iSup (fun t : J ↦ (M.smulEnd (f.spSections t.val)).range) ⟨s,hs⟩
      exact inc x ⟨a,rfl⟩
    exact Submodule.smul_le.mpr fun r hr a _ ↦ Submodule.mem_colon.mp (h hr) a trivial

lemma quotient_closed : IsClosedImmersion (Sp.map (Ideal.Quotient.mk J)) :=
  IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (Ideal.Quotient.mk J))
    Ideal.Quotient.mk_surjective

variable {i : Y ⟶ Z} {g : Y ⟶ Sp (A ⧸ J)}
    (sq : IsPullback i g f (Sp.map (Ideal.Quotient.mk J)))
include sq

lemma thick_closed : IsClosedImmersion i := by
  have := quotient_closed J
  rw [← sq.isoPullback_hom_fst]
  infer_instance

lemma thick_ker : i.ker = (Sp.ideal J).comap f := by
  have := quotient_closed J
  rw [← sq.isoPullback_hom_fst, Scheme.Hom.ker_comp_of_isIso,
    ker_fst_of_isClosedImmersion, Sp.ker_mk]

lemma thick_stalk (x : Z) :
    i.ker.stalk x = J.map (f.spStalk x) := by
  rw [thick_ker f J sq, stalk_comap, Sp.stalk_ideal, Ideal.map_map]
  apply congrArg (fun φ : A →+* Z.Os x ↦ J.map φ)
  apply RingHom.ext
  intro r
  exact congrArg (f.mapOs x) (Sp.raw_apply r (f x)).symm

lemma thick_unit_zero_iff (y : Y) (m : M (i y)) :
    i.map𝒪.unitMod M y m = 0 ↔ m ∈ multiples f M J (i y) := by
  have := thick_closed f J sq
  have h : J.map (f.spStalk (i y)) = RingHom.ker (i.map𝒪 y) :=
    (thick_stalk f J sq (i y)).symm.trans (i.stalk_ker y)
  rw [multiples_stalk, h]
  exact bc_zero_iff (σ := i.map𝒪 y) (i.stalkMap_surjective y) (i.map𝒪.unitMod M y)
    (i.map𝒪.isBC_unitMod M y) m

#print axioms bc_zero_iff
#print axioms multiples_stalk
#print axioms thick_stalk
#print axioms thick_unit_zero_iff
end Q478.Power60
