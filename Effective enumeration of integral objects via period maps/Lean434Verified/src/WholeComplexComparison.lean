import WholeComplexCertificate
import WholePartComparison

/-! # Comparing the complex and ground-field presentations of the modification

A cartesian diagram suffices to transport the window. In particular no
compatibility on the arrows of the two normalizations needs to be proposed
by hand, and the two-step base change is not assumed to be definitionally
the normalization over the complex numbers. -/
open AlgebraicGeometry CategoryTheory Limits NumberField Bridge434.Cech Q478.External
open OAI.NumberTheory.Transcendence
namespace Positive.Whole
noncomputable section
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] NormalModification.qc
variable {S Z : Scheme.{0}} {K : IntermediateField ℚ ℂ} {D : Atlas S} [NumberField K]
  {z : Z ⟶ Sp K} {a : Z ⟶ D.U} {A : AtlasAction D a z}

/-- The embedding used by the complex window is exactly the inclusion of `K`. -/
theorem complex_joint (K : IntermediateField ℚ ℂ) [NumberField K] :
    Sp.map (algebraMap qbar ℂ) ≫ jointBase K = Sp.map (algebraMap K ℂ) := by
  unfold Sp.map jointBase jointMap
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  ext; rfl

namespace NormalModification
variable (M : NormalModification A)
local notation "p" => M.O.ι.fromNormalization

/-- Independence of the specified cartesian model over the complex inclusion. -/
theorem complex_iff_cartesian {Y : Scheme.{0}} {v : Y ⟶ M.O.ι.normalization}
    {ρ : Y ⟶ Sp ℂ} {c : Y ⟶ D.U} (C : AtlasAction D c ρ)
    (sv : IsPullback v ρ (p ≫ z) (Sp.map (algebraMap K ℂ)))
    (hv : (C.compBase (Sp.map (algebraMap K ℂ))).Equivariant M.action v) :
    M.Complex ↔ ComplexWindow C (v ⁻¹ᵁ (p ⁻¹ᵁ M.O)) := by
  let d := Sp.map (algebraMap qbar ℂ)
  let u := pullback.fst (p ≫ z) (jointBase K)
  let t := pullback.snd (p ≫ z) (jointBase K)
  let w := pullback.fst t d
  let r := pullback.snd t d
  have s := IsPullback.of_hasPullback (p ≫ z) (jointBase K)
  have f := IsPullback.of_hasPullback t d
  let B := M.action.baseChange s
  let E := B.baseChange f
  have h : IsPullback (w ≫ u) r (p ≫ z) (Sp.map (algebraMap K ℂ)) := by
    rw [← complex_joint K]; exact f.paste_horiz s
  have he : (E.compBase (Sp.map (algebraMap K ℂ))).Equivariant M.action (w ≫ u) := by
    intro P l x y hxy
    simp only [← Category.assoc]
    exact M.action.baseChange_equivariant s (B.baseChange_equivariant f hxy)
  have hi := ComplexWindow.cartesian_iff h sv he hv (p ⁻¹ᵁ M.O)
  rw [Scheme.Hom.comp_preimage w u] at hi
  exact hi

variable {X : Scheme.{0}} {u : X ⟶ Z} {π : X ⟶ Sp ℂ} {α : X ⟶ D.U}
  {B : AtlasAction D α π} (N : NormalModification B)
local notation "q" => N.O.ι.fromNormalization

/-- An honest comparison square for the normalizations suffices. The bound
on the window is pulled back using the two projections of that square. -/
theorem complex_iff_normalization [GroupoidLaws D]
    (sz : IsPullback u π z (Sp.map (algebraMap K ℂ)))
    (hu : (B.compBase (Sp.map (algebraMap K ℂ))).Equivariant A u)
    (ho : u ⁻¹ᵁ M.O = N.O) {v : N.O.ι.normalization ⟶ M.O.ι.normalization}
    (sn : IsPullback v q p u) : M.Complex ↔ ComplexWindow N.action (q ⁻¹ᵁ N.O) := by
  have hv : (N.action.compBase (Sp.map (algebraMap K ℂ))).Equivariant M.action v :=
    M.comparison_equivariant N hu sn.w ho.ge
  rw [M.complex_iff_cartesian N.action (sn.paste_vert sz) hv,
    ← Scheme.Hom.comp_preimage v p,sn.w,Scheme.Hom.comp_preimage q u,ho]

/-- The required open comparison follows from flat pointwise descent of
smoothness. No smoothness or finite presentation of `ℂ/K` is used here. -/
theorem complex_iff_smooth [GroupoidLaws D] [LocallyOfFiniteType z] [LocallyOfFiniteType π]
    (sz : IsPullback u π z (Sp.map (algebraMap K ℂ)))
    (hu : (B.compBase (Sp.map (algebraMap K ℂ))).Equivariant A u)
    (hm : M.O = z.smoothLocus) (hn : N.O = π.smoothLocus)
    {v : N.O.ι.normalization ⟶ M.O.ι.normalization} (sn : IsPullback v q p u) :
    M.Complex ↔ ComplexWindow N.action (q ⁻¹ᵁ N.O) := by
  apply M.complex_iff_normalization N sz hu _ sn
  rw [hm,hn,smoothLocus_field_pullback sz]

end NormalModification
#print axioms complex_joint
#print axioms NormalModification.complex_iff_cartesian
#print axioms NormalModification.complex_iff_normalization
#print axioms NormalModification.complex_iff_smooth
end
end Positive.Whole
