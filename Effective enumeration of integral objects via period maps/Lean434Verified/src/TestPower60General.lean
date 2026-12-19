import TestPower60PositiveChart
import OAI.NumberTheory.Transcendence.Geo.Proj.Bertini
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.CharZero.Infinite

/-! General cuts of an SNC pair in a prescribed ample linear system.
The actual first-jet Bertini theorem provides transversality. Properness
makes the distinguished chart of an ample unit locus affine. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Limits Filter Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {Z : Scheme.{0}}

/-- On a proper scheme over an affine base, an ample unit open is affine. -/
theorem affine_of_ampleUnit {S : Scheme.{0}} [IsAffine S] (f : Z ⟶ S) [IsProper f]
    {U : Z.Opens} (h : Scheme.AmpleUnit (U : Set Z)) : IsAffineOpen U := by
  obtain ⟨ι, _, v, k, _, hk⟩ := ampleUnit_chart f h
  have : IsProper (prod.lift f v) :=
    (IsProper.comp_iff (g := prod.fst)).mp (by rw [prod.lift_fst]; infer_instance)
  have : IsClosedImmersion (prod.lift f v) :=
    ⟨⟨(prod.lift f v).isEmbedding, (prod.lift f v).isClosedMap.isClosed_range⟩⟩
  have eq : prod.lift f v ⁻¹ᵁ PSpace.relChart S k = U := by
    rw [PSpace.relChart, ← Scheme.Hom.comp_preimage, prod.lift_snd]
    exact SetLike.ext hk
  rw [← eq]
  exact (PSpace.isAffineOpen_relChart S k).preimage _

variable {K : Type} [Field K] [Infinite K] {f : Z ⟶ Sp K} [IsProjective f]
    {ι : Type} {D : ι → Z.IdealSheafData} {A : Z.Line}

/-- A very ample system has a section meeting the entire labelled SNC pair
transversely, with the prescribed principal stalks and affine complement. -/
theorem general_section (hD : f.SNC D) (hA : A.IsVeryAmple f) :
    ∃ (a : Z.Raw) (J : Z.IdealSheafData), A.Reg a ∧
      (∀ x, J.stalk x = Ideal.span {a x}) ∧
      f.SNC (Option.elim · J D) ∧ IsAffineOpen J.support.compl := by
  have := IsProjective.isProper f
  have := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨σ, _, t, ht, _⟩ := LineBundle.isVeryAmple_iff.mp hA
  let := Fintype.ofFinite σ
  obtain ⟨c, J, hJ, snc⟩ := (hD.bertini A.reg_zero ht.reg
    (ht.hasCoords.jetSeparatesAt f)).exists
  let a : Z.Raw := ∑ i, f.spCoord (c i) * t i
  have ha : A.Reg a := f.reg_sum_spCoord ht.reg c
  have stalk (x) : J.stalk x = Ideal.span {a x} := by
    simpa only [zero_add] using hJ x
  refine ⟨a, J, ha, stalk, snc, affine_of_ampleUnit f ⟨A, a, hA.isAmple, ha, ?_⟩⟩
  intro x
  change IsUnit (a x) ↔ x ∉ J.support
  rw [mem_support_iff_stalk_ne_top, not_ne_iff, stalk, Ideal.span_singleton_eq_top]

/-- All sufficiently high powers of the given ample line have transverse
sections, not just a cofinal sequence of powers. Smoothness follows from `hD`. -/
theorem general_power (hD : f.SNC D) (hA : A.IsAmple) :
    ∀ᶠ n : ℕ in atTop, ∃ (a : Z.Raw) (J : Z.IdealSheafData), (A ^ n).Reg a ∧
      (∀ x, J.stalk x = Ideal.span {a x}) ∧
      f.SNC (Option.elim · J D) ∧ IsAffineOpen J.support.compl := by
  have := hD.smooth
  exact (hA.eventually_isVeryAmple f).mono fun _ hn => general_section hD hn

#print axioms affine_of_ampleUnit
#print axioms general_section
#print axioms general_power
end Q478.Power60
