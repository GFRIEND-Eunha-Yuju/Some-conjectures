import TestHigher52CurveCut
import TestMovingPull46

/-! Mixed signs for the actual moving-curve condition and effective divisors. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
open SatSingular
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {M S L : X.Line}
variable [IsIntegral X] [IsProjective π] [Smooth π]

/-- `d` unrelated generated factors suffice. The last factor need not be generated. -/
theorem cutInt_nonpos_of_moving (hp : Numerical.Pure π (d+1)) {xs : List X.Line}
    (hx : xs.length = d) (ha : ∀ A ∈ xs, A.GloballyGenerated) (hs : NonpositiveOnMoving X S) :
    cutInt π (xs++[S]) ≤ 0 := by
  obtain ⟨E,hE,ho,ht⟩ := hs
  refine cutInt_nonpos_of_tests hp hx ha hE ho (fun t h ↦ ?_)
  have hdeg := ht t h
  change (degree (t.i.lineMap S) : ℝ) ≤ 0 at hdeg
  exact_mod_cast hdeg

/-- A cut by powers of a generated line tests the moving sign in all dimensions. -/
theorem mixedCut_nonpos_of_moving (hp : Numerical.Pure π (d+1))
    (hM : M.GloballyGenerated) (hS : NonpositiveOnMoving X S) : mixedCut π d M S ≤ 0 := by
  refine cutInt_nonpos_of_moving hp (List.length_replicate ..) ?_ hS
  intro A hA
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hA
  exact hM

/-- Effectivity of the first entry is enough for a nonnegative mixed number.
The closed locus to avoid comes from the very section witnessing effectivity. -/
theorem cutInt_nonneg_of_eff (hp : Numerical.Pure π (d+1)) {xs : List X.Line}
    (hx : xs.length = d) (ha : ∀ A ∈ xs, A.GloballyGenerated) (hl : Eff L) :
    0 ≤ cutInt π (L::xs) := by
  have hm : NonpositiveOnMoving X (1/L) := by
    obtain ⟨s,hs,x,hx⟩ := hl
    refine ⟨(X.unitOpen s : Set X)ᶜ,(X.unitOpen s).isOpen.isClosed_compl,
      ⟨x,not_not.mpr (hs.mem_unitOpen.mpr hx)⟩,fun t ht ↦ ?_⟩
    obtain ⟨_,⟨y,rfl⟩,hy⟩ := Set.not_subset.mp ht
    have hu := hs.mem_unitOpen.mp (not_not.mp hy)
    change Surface44.ev t (numClass (1/L)) ≤ 0
    rw [numClass_div π,numClass_one π,map_sub,map_zero,sub_nonpos]
    apply Surface44.nonneg_of_restriction π hs
    intro hz
    exact (hu.map (t.i.mapOs y)).ne_zero (congrFun hz y)
  have h := cutInt_nonpos_of_moving hp hx ha hm
  have p : (1/L::xs).Perm (xs++[1/L]) := by simpa using perm_front (1/L) xs []
  rw [← cutInt_perm hp (by simp [hx]) p,cutInt_div hp hx,cutInt_one hp hx,sub_nonpos] at h
  exact h

#print axioms cutInt_nonpos_of_moving
#print axioms mixedCut_nonpos_of_moving
#print axioms cutInt_nonneg_of_eff
end Positive.Active.Deng.Higher52
end
