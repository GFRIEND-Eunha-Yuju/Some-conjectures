import DimSearch
import DimRank
import DimTest
import DimEff

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta.Geometry Bridge434.Jac MvPolynomial
open OAI.NumberTheory.Transcendence.Effective

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 3000000

abbrev DimensionInput := Coeff × EqPatch × List Poly

noncomputable def rankTest (u : DimensionInput) (j : ℕ) : Bool :=
  !(patchTest u.1 (u.2.1.1, u.2.1.2 ++ minorList u.2.1.1 (u.2.1.1 - j) u.2.2))

noncomputable def patchDimension (u : DimensionInput) : ℕ :=
  ((List.range (u.2.1.1 + 1)).find? (rankTest u)).getD 0

theorem rankTest_computable : Computable₂ rankTest := by
  let test : Coeff × EqPatch → Bool := fun z => patchTest z.1 z.2
  let minors : ℕ × ℕ × List Poly → List Poly := fun z => minorList z.1 z.2.1 z.2.2
  have ht := eff_iff_computable.mpr (show Computable test from patchTest_computable)
  have hm := eff_iff_computable.mpr (show Computable minors from minorList_computable)
  change Computable (fun z : DimensionInput × ℕ =>
    !(test (z.1.1, z.1.2.1.1, z.1.2.1.2 ++
      minors (z.1.2.1.1, z.1.2.1.1 - z.2, z.1.2.2))))
  apply eff_iff_computable.mp
  eff

theorem patchDimension_computable : Computable patchDimension :=
  firstNat_computable (fun u : DimensionInput => u.2.1.1) rankTest
    (Computable.fst.comp (Computable.fst.comp Computable.snd)) rankTest_computable

theorem patchDimension_correct {K : Type} [Field K] [NumberField K] {X : Scheme.{0}}
    {π : X ⟶ Sp K} {P : Patch π} {q : EqPatch} {α : K} {c : Coeff} {n : ℕ}
    (h : SmoothN π n) (hc : c.Represents α) (hq : q.Encodes α P) (ps : List Poly)
    (hs : Ideal.span (Set.range (fun i : Fin ps.length => (ps.get i).val α P.n)) = P.ideal)
    (hne : (P.U : Set X).Nonempty) :
    patchDimension (c, q, ps) = n ∧ n ≤ P.n := by
  obtain ⟨F, inst, alg, y, hy, hu⟩ := patch_point P hne
  letI : Field F := inst
  letI : Algebra K F := alg
  have hr := patch_gradient_rank P _ hs y hy hu h
  have hn : n ≤ P.n := by omega
  refine ⟨firstNat_correct q.1 n (rankTest (c, q, ps)) (by rw [hq.1]; exact hn) ?_, hn⟩
  intro j
  change (!patchTest c (q.1, q.2 ++ minorList q.1 (q.1 - j) ps)) = true ↔ _
  have neg (b : Bool) : (!b) = true ↔ ¬ b = true := by cases b <;> decide
  rw [neg, patchTest_extra hc hq, hq.1]
  constructor
  · intro ht
    by_contra he
    exact ht ⟨F, inst, alg, y, hy, hu,
      (minorList_rank α (P.ev y) ps _).mpr (by omega)⟩
  · intro hj
    rintro ⟨L, fieldL, algebraL, x, hx, hxU, hz⟩
    letI : Field L := fieldL
    letI : Algebra K L := algebraL
    have hdim := patch_gradient_rank P _ hs x hx hxU h
    have hsmall := (minorList_rank α (P.ev x) ps _).mp hz
    omega

#print axioms patchDimension_computable
#print axioms patchDimension_correct

end Q478.External
