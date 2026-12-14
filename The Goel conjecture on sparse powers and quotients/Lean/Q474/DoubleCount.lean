import Q474.Concrete

/-! Two applications of the solver at points of bounded degree.
The only inequalities supplied here are the comparisons with the chosen
presentations and contact counts.  Neither height inequality is a premise. -/
namespace Q474
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta (Input Cut Patch)
open OAI.NumberTheory.EffectiveVojta.Solvers
open Finset
attribute [local instance] FieldOfDefinition.num

structure Lift (P : Problem) where
  point : AlgPt P.π
  field : FieldOfDefinition point
  degree : Module.finrank P.K field.F ≤ P.b
  lift : P.Y.pt (AlgebraicClosure P.K)
  projection : lift.hom ≫ P.f = point.val

namespace Lift
variable {P : Problem}

def off (x : Lift P) (Z : Set P.X) : Prop :=
  supp x.point.val ∉ Z ∧ supp x.point.val ∉ P.D.support

noncomputable def correction (x : Lift P) (C : ℤ) : ℝ :=
  (P.ε : ℝ) * P.hA.height x.lift + normalizedLogDiscriminant x.field.F + C

noncomputable def count (x : Lift P) : ℝ := P.contact.count ⟨x.field.desc.val⟩

theorem estimate {Z : Set P.X} {C : ℤ} (x : Lift P) (hc : P.Correct Z C)
    (hx : x.off Z) : P.hKD.height x.lift ≤ x.count + x.correction C := by
  unfold count correction
  linarith only [(hc x.point hx.1 hx.2 x.field x.degree).2 x.lift x.projection]
end Lift

/-- The combined inequality has one radical term, even when the
exceptional multiplicities require an arbitrarily large multiplier. -/
def DoubleEstimate (P Q : Problem) (Z : Set P.X) (W : Set Q.X) (C D : ℤ) : Prop :=
  ∀ (x : Lift P) (y : Lift Q), x.off Z → y.off W →
  ∀ (n : ℕ) (c m H : Fin n → ℝ) (L height radical logIndex : ℝ),
    1 ≤ L → (∀ i, m i ≤ L * c i) → (∀ i, 0 ≤ H i) →
    (∑ i, c i * H i) ≤ P.hKD.height x.lift →
    height + (∑ i, (c i - m i) * H i) ≤ Q.hKD.height y.lift →
    x.count ≤ logIndex → y.count ≤ radical + logIndex →
    height ≤ radical + L * logIndex + (L - 1) * x.correction C + y.correction D

theorem double_estimate_of_correct {P Q : Problem} {Z : Set P.X} {W : Set Q.X}
    {C D : ℤ} (hp : P.Correct Z C) (hq : Q.Correct W D) :
    DoubleEstimate P Q Z W C D := by
  intro x y hx hy n c m H L height radical logIndex hL hc hh h1 h2 h3 h4
  have h5 := x.estimate hp hx
  have h6 := y.estimate hq hy
  have h := Counting.combine univ c m H L height radical logIndex 0 0
    (x.correction C) (y.correction D) hL (fun i _ => hc i) (fun i _ => hh i)
    (by linarith only [h1,h3,h5]) (by linarith only [h2,h4,h6])
  simpa using h

set_option synthInstance.maxSize 1000 in
theorem effective_double_estimate :
    ∃ f : Input →. Cut × ℤ, Partrec f ∧
      ∀ P Q : Problem, ∃ (a : P.K) (b : Q.K) (u v : Input) (e d : Cut) (C D : ℤ)
        (p : Patch P.π) (q : Patch Q.π),
        P.Encoded a u ∧ Q.Encoded b v ∧
        (e,C) ∈ f u ∧ (d,D) ∈ f v ∧ 0 < C ∧ 0 < D ∧
        P.patches[e.1]? = some p ∧ Q.patches[d.1]? = some q ∧
        IsClosed (P.exception a p e.2) ∧ P.exception a p e.2 ≠ Set.univ ∧
        IsClosed (Q.exception b q d.2) ∧ Q.exception b q d.2 ≠ Set.univ ∧
        DoubleEstimate P Q (P.exception a p e.2) (Q.exception b q d.2) C D := by
  obtain ⟨f,hf,h⟩ := two_bounds
  refine ⟨f,hf,?_⟩
  intro P Q
  obtain ⟨a,b,u,v,e,d,C,D,p,q,hu,hv,he,hd,hC,hD,hp,hq,hpc,hpn,hqc,hqn,h₁,h₂⟩ := h P Q
  exact ⟨a,b,u,v,e,d,C,D,p,q,hu,hv,he,hd,hC,hD,hp,hq,hpc,hpn,hqc,hqn,
    double_estimate_of_correct h₁ h₂⟩

end Q474
