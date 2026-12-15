import PositiveFlatShift
open Topology
open scoped unitInterval
namespace Positive
set_option maxHeartbeats 3500000
variable {A E X : Type} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
  [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]

theorem flat_descent {p : E → X} (hp : IsCoveringMap p) (q : C(A,X))
    (ho : IsOpenMap q) (hs : Function.Surjective q) (a : A) (e : E) (he : p e = q a)
    {ι : Type} (shiftMap : ι → A → A) (hc : ∀ i, Continuous (shiftMap i))
    (hq : ∀ i y, q (shiftMap i y) = q y)
    (gen : ∀ f : A → E, (∀ i y, f (shiftMap i y) = f y) → ∀ y z, q y = q z → f y = f z)
    (γ : ∀ i, Path a (shiftMap i a))
    (hclosed : ∀ i, hp.liftPath ((γ i).map q.continuous).toContinuousMap e
      (((γ i).map q.continuous).source.trans he.symm) 1 = e) :
    ∃ s : C(X,E), s (q a) = e ∧ ∀ x, p (s x) = x := by
  obtain ⟨F,⟨ha,hF⟩,_⟩ := hp.existsUnique_continuousMap_lifts q a e he
  have eq (y : A) : p (F y) = q y := congrFun hF y
  have inv (i : ι) : F ∘ shiftMap i = F := by
    have hw : p ∘ F ∘ shiftMap i = p ∘ F :=
      funext fun y => (eq _).trans ((hq i y).trans (eq y).symm)
    apply flat_shift_of_lift hp F.continuous (shiftMap i) (hc i) hw (γ i)
      ((γ i).map q.continuous).toContinuousMap (fun t => (eq _).symm)
      (((γ i).map q.continuous).source.trans (eq a).symm)
    simpa only [ha] using hclosed i
  have hf := gen F (fun i => congrFun (inv i))
  have sur := hs
  choose u hu using sur
  let s : X → E := fun x => F (u x)
  have es (y : A) : s (q y) = F y := hf _ _ (hu _)
  have cs : Continuous s := by
    apply (ho.isQuotientMap q.continuous hs).continuous_iff.mpr
    rw [show s ∘ q = F from funext es]
    exact F.continuous
  exact ⟨⟨s,cs⟩,(es a).trans ha,fun x => (eq (u x)).trans (hu x)⟩

#print axioms flat_descent
end Positive


