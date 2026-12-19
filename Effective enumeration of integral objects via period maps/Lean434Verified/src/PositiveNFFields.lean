import Mathlib

open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors

namespace Positive
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 1800
set_option backward.isDefEq.respectTransparency false

theorem nf_fields {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType π] {ι : Type} (U : ι → X.Opens)
    (ha : ∀ i, IsAffineOpen (U i)) (hi : ∀ i, IsIntegral (U i).toScheme)
    (hc : ∀ x : X, ∃ i, x ∈ U i) :
    ∃ (K : ι → Type) (_ : ∀ i, Field (K i)) (g : ∀ i, Γ(X, ⊤) →+* K i),
      Function.Injective (fun b => fun i => g i b) ∧
      ∀ i, ((g i).comp ((Scheme.ΓSpecIso (.of ℂ)).inv ≫ π.appTop).hom).EssFiniteType := by
  letI : ∀ i, IsDomain Γ(X, U i) := fun i => by
    letI := hi i
    exact MulEquiv.isDomain Γ((U i).toScheme, ⊤)
      (U i).topIso.symm.commRingCatIsoToRingEquiv.toMulEquiv
  refine ⟨fun i => FractionRing Γ(X, U i), fun i => inferInstance,
    fun i => (algebraMap Γ(X, U i) (FractionRing Γ(X, U i))).comp
      (X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op).hom, ?_, ?_⟩
  · intro a b h
    refine X.sheaf.eq_of_locally_eq' U ⊤ (fun _ => homOfLE le_top)
      (fun x _ => TopologicalSpace.Opens.mem_iSup.mpr (hc x)) a b ?_
    intro i
    exact IsFractionRing.injective Γ(X, U i) (FractionRing Γ(X, U i)) (congrFun h i)
  · intro i
    have hbase := RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of ℂ)).inv.hom
      ((ConcreteCategory.isIso_iff_bijective (Scheme.ΓSpecIso (.of ℂ)).inv).mp
        inferInstance).surjective
    have hlocal := π.finiteType_appLE (isAffineOpen_top _) (ha i) le_top
    have hfrac : (algebraMap Γ(X, U i) (FractionRing Γ(X, U i))).EssFiniteType :=
      RingHom.essFiniteType_algebraMap.mpr
        (Algebra.EssFiniteType.of_isLocalization _ (Γ(X, U i))⁰)
    have hcomp := RingHom.EssFiniteType.comp (hlocal.comp hbase).essFiniteType hfrac
    exact hcomp

end Positive
