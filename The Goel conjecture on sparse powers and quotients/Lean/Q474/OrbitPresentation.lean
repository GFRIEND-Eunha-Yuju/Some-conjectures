import Q474.TensorHeight

open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Vojta.Geometry.Bridge (sheaf)
namespace Q474

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π] {ι : Type} [Fintype ι]

attribute [local instance] IsProjective.isProper

/-- Use the same powers of an ample line to clear both generator systems.
The resulting height identity is exact on all number-field points. -/
theorem orbit_presentation (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (hbig : OAI.NumberTheory.Vojta.Geometry.Big
      (OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support))
    (N : X.Line) (t : ι → X.Raw) (ht : N.Generates t) :
    ∃ (a : ℕ) (A : X.Modules) (H : Presentation (FixedRank.logCanonicalBundle π D))
      (G : Presentation A), 0 < a ∧ IsLine A ∧ Big π A ∧
      ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
      G.height x = (a : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)) := by
  let L := OAI.NumberTheory.Vojta.Geometry.logCanonical π D.support
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  obtain ⟨a,ha,_,hA⟩ := ((eventually_gt_atTop 0).and (hbig.eventually_eff_big N⁻¹)).exists
  rw [← div_eq_mul_inv] at hA
  obtain ⟨B,hB⟩ := IsProjective.exists_isAmple π
  obtain ⟨k,hk,hs⟩ := ((hB.eventually_globallyGenerated_mul L).and
    hB.eventually_globallyGenerated).exists
  rw [mul_comm] at hk
  obtain ⟨I,hI,r,hr⟩ := hk.exists_generates
  obtain ⟨J,hJ,s,hs⟩ := hs.exists_generates
  letI := Fintype.ofFinite I
  letI := Fintype.ofFinite J
  have hrep := represents_sheaf (L^a / N)
  obtain ⟨H,G,he⟩ := adapted_error (FixedRank.represents_logCanonicalBundle π nc)
    a hrep r s t hr hs ht
  exact ⟨a,_,H,G,ha,hrep.line,(hrep.big_iff π).mpr hA,he⟩

end Q474
