import Q474.Geometry.SolverCut

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Effective

namespace Q474.Geometry
noncomputable section

local instance groundNumberOpen (K : Type) [Field K] [NumberField K] :
    NumberField (ground K) := NumberField.of_module_finite K _

set_option synthInstance.maxSize 3000
set_option maxHeartbeats 3000000 in
theorem effective_projected_cut :
    Can (INPUT u : Input, ALL (K : Type) [Field K] [NumberField K] (X : Scheme.{0})
        [IsIntegral X] (π : X ⟶ sp K) [Smooth π] [IsProjective π] (ι : Type) [Fintype ι]
        (D : X.IdealSheafData) (nc : HasNormalCrossings D)
        (A : X.Modules) (line : IsLine A) (big : Big π A)
        (H : Presentation (FixedRank.logCanonicalBundle π D)) (G : Presentation A)
        (contact : Solvers.Contact π D.support)
        (Q : Patch π) (hp : (Q.U : Set X).Nonempty)
        (d : ℕ) (hd : 0 < d) (t : ι → X.Raw)
        (_ : ∀ (E : Type) [Field E] [NumberField E] (x : X.pt E),
          G.height x = (d : ℝ) * H.height x - projectiveHeight (fun j => x.eval (t j)))
        (a : K) (_ : (projectiveInput π D nc A line big H G contact Q hp
          (1 / (d : ℚ)) (by positivity)).Encoded a u),
      FIND v : Poly × ℕ, (Q.outside a v.1 : Set X).Nonempty ∧
        ∀ y : X.pt K, π.pt y = Sp.pt (RingHom.id K) →
          y.support ∈ Q.outside a v.1 → y.support ∉ D.support →
          projectiveHeight (fun i => y.eval (t i)) ≤
            (d : ℝ) * (contact.count (y.map (algebraMap K (ground K))) +
              normalizedLogDiscriminant (ground K) + v.2)) := by
  eff_intro u K _ _ X _ π _ _ ι _ D nc A line big H G contact Q hp d hd t he a hu
  let P := projectiveInput π D nc A line big H G contact Q hp (1 / (d : ℚ)) (by positivity)
  eff_obtain v hv := effective_solver_cut u ⟨P,a,hu⟩
  · eff
  eff_use (v.1.2,v.2.toNat)
  · eff
  exact projected_solver_cut π D nc A line big H G contact Q hp d hd t he a v.1 v.2
    hv.1 (hv.2 P a hu)

end
end Q474.Geometry
