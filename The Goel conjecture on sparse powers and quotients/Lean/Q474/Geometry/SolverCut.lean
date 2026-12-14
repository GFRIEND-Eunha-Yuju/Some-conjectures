import Q474.ProjectedBound
import Q474.GroundPoint
import Q474.Geometry.WordSearch

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry
noncomputable section

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 2200000 in
theorem effective_solver_cut :
    Can (INPUT u : Input, ALL _ : ∃ (P : Solvers.Problem) (a : P.K), P.Encoded a u,
      FIND v : Cut × ℤ, 0 < v.2 ∧ ∀ (P : Solvers.Problem) (a : P.K),
        P.Encoded a u → P.Solved a v.1 v.2) := by
  obtain ⟨f,hf,hs⟩ := Solvers.solve_correct
  apply can_iff_partrec.mpr
  refine ⟨f,hf,?_⟩
  rintro u ⟨P,a,hu⟩
  obtain ⟨e,C,he,hC,_⟩ := hs u P a hu
  refine ⟨(e,C),he,hC,?_⟩
  intro Q b hq
  obtain ⟨d,D,hd,_,h⟩ := hs u Q b hq
  have eq : (e,C) = (d,D) := Part.mem_unique he hd
  rw [eq]
  exact h

variable {K : Type} [Field K] [NumberField K] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp K) [Smooth π] [IsProjective π] {ι : Type} [Fintype ι]
attribute [local instance] IsProjective.isProper FieldOfDefinition.num
local instance groundNumberCut : NumberField (ground K) := NumberField.of_module_finite K _

set_option maxHeartbeats 2400000 in
theorem projected_solver_cut
    (D : X.IdealSheafData) (nc : HasNormalCrossings D)
    (A : X.Modules) (line : IsLine A) (big : Big π A)
    (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
    (contact : Solvers.Contact π D.support)
    (Q : Patch π) (hp : (Q.U : Set X).Nonempty)
    (d : ℕ) (hd : 0 < d) (t : ι → X.Raw)
    (he : ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
      G.height x = (d : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)))
    (a : K) (e : Cut) (C : ℤ) (hC : 0 < C)
    (hs : (projectiveInput π D nc A line big H G contact Q hp
      (1 / (d : ℚ)) (by positivity)).Solved a e C) :
    (Q.outside a e.2 : Set X).Nonempty ∧
      ∀ y : X.pt K, π.pt y = Sp.pt (RingHom.id K) →
        y.support ∈ Q.outside a e.2 → y.support ∉ D.support →
        projectiveHeight (fun i => y.eval (t i)) ≤
          (d : ℝ) * (contact.count (y.map (algebraMap K (ground K))) +
            normalizedLogDiscriminant (ground K) + C.toNat) := by
  obtain ⟨p,hi,_,hne,hcorrect⟩ := hs
  change [Q][e.1]? = some p at hi
  have eq : p = Q := List.mem_singleton.mp (List.mem_of_getElem? hi)
  subst p
  constructor
  · change (Q.outside a e.2 : Set X)ᶜ ≠ Set.univ at hne
    exact Set.nonempty_iff_ne_empty.mpr (fun h => hne (by rw [h, Set.compl_empty]))
  intro y hy hq hD
  let x := groundPoint y hy
  have hx : supp (extendPoint x).val = y.support :=
    (rationalSupport x).trans (ground_support y hy)
  have hq' : supp (extendPoint x).val ∉ (Q.outside a e.2 : Set X)ᶜ := by
    rw [hx]
    exact fun h => h hq
  have hd' : supp (extendPoint x).val ∉ D.support := by rwa [hx]
  have h := (hcorrect (extendPoint x) hq'
    hd' (rationalField x) (rationalDegree x)).2
    ⟨(extendPoint x).val⟩ (Category.comp_id _)
  change H.height (Comparison.schemePoint (extendPoint x)) ≤
    contact.count (Comparison.schemePoint x) + normalizedLogDiscriminant (ground K) +
      (((1 / (d : ℚ)) : ℚ) : ℝ) * G.height (Comparison.schemePoint (extendPoint x)) +
        (C : ℝ) at h
  have hpt : (Comparison.schemePoint x).map (ground K).val.toRingHom =
      Comparison.schemePoint (extendPoint x) := rfl
  have := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K)
  rw [← hpt, Presentation.height_map, Presentation.height_map, he, ground_height y hy] at h
  push_cast at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h' := mul_le_mul_of_nonneg_left h hd'.le
  rw [mul_add, mul_add, ← mul_assoc (d : ℝ) (1 / (d : ℝ)),
    mul_one_div_cancel hd'.ne', one_mul] at h'
  change projectiveHeight _ ≤ (d : ℝ) * (contact.count (Comparison.schemePoint x) +
    normalizedLogDiscriminant (ground K) + C.toNat)
  rw [show (C.toNat : ℝ) = C by exact_mod_cast Int.toNat_of_nonneg hC.le]
  linarith only [h']

end
end Q474.Geometry
