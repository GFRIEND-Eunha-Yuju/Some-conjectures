import TestGrowth55Birat
import OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations
import OAI.NumberTheory.Transcendence.Geo.QC.LineDuality

/-! Identify the section-counting conventions used by the geometric
volume and numerical intersection libraries, via evaluation at the generic point. -/
noncomputable section
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence LineBundle
open OAI.NumberTheory.Vojta.Geometry Numerical
namespace Positive.Active.Deng.Growth55
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X]

theorem hd_eq (π : X ⟶ Sp K) (L : X.Line) : hd π L = (Volume.h0 π L : ℤ) := by
  let := π.spFn.toAlgebra
  let f : S π L.toMod →ₗ[K] Volume.sections π L := {
    toFun := fun s ↦ ⟨_,_,L.reg_sections s,rfl⟩
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }
  have b : Function.Bijective f := by
    constructor
    · intro s t e
      have h := (L.reg_sections s).eq_of_atGen_eq (L.reg_sections t) (congrArg Subtype.val e)
      change @Eq L.toMod.Sections s t
      ext x
      exact congrFun h x
    · rintro ⟨_,u,hu,rfl⟩
      exact ⟨L.sectionOfReg _ hu,rfl⟩
  exact congrArg Int.ofNat (LinearEquiv.ofBijective f b).finrank_eq

/-- Dilation inequality with the section-counting convention of the
finite-difference intersection theory. -/
theorem uniform_hd [CharZero K] [IsAlgClosed K] (π : X ⟶ Sp K) [IsProper π]
    {A : X.Line} (ha : Big A) :
    ∃ r : ℕ, 0 < r ∧ ∀ {Y : Scheme.{0}} [IsIntegral Y] (f : Y ⟶ X) [IsProper f],
      Birat f → ∀ (M : Y.Line) (k : ℤ), 0 < k →
        hd (f ≫ π) M * k ^ Volume.dim X ≤ hd (f ≫ π) ((M * f.lineMap (A^r))^k) := by
  obtain ⟨r,hr,h⟩ := uniform_birat π ha
  refine ⟨r,hr,?_⟩
  intro Y hy f pf hb M k hk
  have ht := h f hb M k.toNat (by omega)
  rw [hd_eq,hd_eq,← Int.toNat_of_nonneg hk.le,zpow_natCast]
  exact_mod_cast ht

#print axioms hd_eq
#print axioms uniform_hd
end Positive.Active.Deng.Growth55
