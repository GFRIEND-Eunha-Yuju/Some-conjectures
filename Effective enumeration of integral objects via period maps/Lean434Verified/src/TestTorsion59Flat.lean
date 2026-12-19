import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull
import OAI.NumberTheory.Transcendence.Geo.QC.CohBC
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.FractionRing

/-! The generic fibre of the composite projection is enough. The ambient
scheme need not be affine, and there is no assumption that higher cohomology
vanishes on a neighbourhood of the exceptional fibre. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 7500
set_option synthInstance.maxHeartbeats 650000

lemma killed_of_bc {R S : Type} [CommRing R] [IsDomain R] [Field S] [Algebra R S]
    [IsFractionRing R S] {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module S N] {f : M → N}
    (h : IsBC (algebraMap R S) f) (z : Subsingleton N) (x : M) :
    ∃ r : R, r ≠ 0 ∧ r • x = 0 := by
  let : Module R N := Module.compHom N (algebraMap R S)
  have : IsScalarTower R S N := .of_algebraMap_smul (fun _ _ => rfl)
  let l : M →ₗ[R] N := ⟨h.linearMap.toAddHom, h.map_smul⟩
  have : IsLocalizedModule R⁰ l :=
    (isLocalizedModule_iff_isBaseChange R⁰ S l).mpr (IsBC.isBaseChange h)
  obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_zero_iff R⁰ l (m := x)).mp (z.elim _ _)
  exact ⟨s,nonZeroDivisors.ne_zero s.property,hs⟩

/-- Actual torsion of each class over the affine base, by flat base change
and affine vanishing on the generic fibre. -/
theorem killed {A : Type} [CommRing A] [IsDomain A] {Z : Scheme.{0}}
    [CompactSpace Z] [QuasiSeparatedSpace Z] (f : Z ⟶ Sp A)
    (aff : IsAffine (pullback f (Sp.map (algebraMap A (FractionRing A)))))
    {M : ModSh.{0,0,0} Z.𝒪} (hm : M.QC) {j : ℤ} (hj : 0 < j) :
    letI := M.scalar f.spSections
    ∀ x : M.H j, ∃ r : A, r ≠ 0 ∧ r • x = 0 := by
  let σ := algebraMap A (FractionRing A)
  let g := pullback.snd f (Sp.map σ)
  let p := pullback.fst f (Sp.map σ)
  have flat : σ.Flat := RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ A⁰)
  let N := p.map𝒪.pullMod M
  let := M.scalar f.spSections
  let := N.scalar g.spSections
  have hn : N.QC := (p.map𝒪.isBC_unitMod M).qc hm
  have hz : Subsingleton (N.H j) := hn.acyclic j hj
  have h := (QC.flatBC (IsPullback.of_hasPullback f (Sp.map σ)) flat).module
    (p.map𝒪.unitMod M) hm (p.map𝒪.isBC_unitMod M) j
  exact killed_of_bc h hz

#print axioms killed_of_bc
#print axioms killed
end Q478.Torsion59
