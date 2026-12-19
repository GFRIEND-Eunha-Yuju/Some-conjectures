import Q478.ResKlt
import Q478.ResIntegration

namespace Q478.Res

/-- In local coordinates the horizontal equations are continuous functions
of a test point and a tangent vector. Their pullbacks vanish upstairs, and
the differential of the projection is surjective over a dense set. -/
theorem horizontal_on_test_space {X Y E F V : Type*}
    [TopologicalSpace X] [TopologicalSpace V] [T2Space V] [Zero V]
    (π : Y → X) (dπ : Y → F → E) (eqn : X → E → V)
    (hc : ∀ v, Continuous (fun x => eqn x v))
    (hpull : ∀ y w, eqn (π y) (dπ y w) = 0)
    (hd : Dense {x | ∃ y, π y = x ∧ Function.Surjective (dπ y)}) :
    ∀ x v, eqn x v = 0 := by
  intro x v
  have hsub : {z | ∃ y, π y = z ∧ Function.Surjective (dπ y)} ⊆
      {z | eqn z v = 0} := by
    rintro _ ⟨y, rfl, hy⟩
    obtain ⟨w, rfl⟩ := hy v
    exact hpull y w
  exact closure_minimal hsub (isClosed_eq (hc v) continuous_const) (hd x)

/-- The topological descent on a neighbourhood. The map to the orbit space
needs no topology. Local single-valued continuation supplies the lift.
Analytic descent and horizontality require further geometric arguments. -/
theorem descend_period_lift {X Y D P : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [MetricSpace D]
    (π : Y → X) (period : X → P) (q : D → P) (lift : Y → D)
    (hπ : Continuous π) (hclosed : IsClosedMap π)
    (hfib : ∀ x, IsConnected (π ⁻¹' {x}))
    (hperiod : ∀ p, (period ⁻¹' {p}).Finite)
    (horbit : ∀ p, (q ⁻¹' {p}).Countable)
    (hcont : Continuous lift) (hcomp : ∀ y, q (lift y) = period (π y)) :
    ∃! g : X → D, Continuous g ∧ (∀ y, g (π y) = lift y) ∧
      (∀ x, q (g x) = period x) ∧ (∀ d, (g ⁻¹' {d}).Finite) := by
  have hsurj : Function.Surjective π := fun x => (hfib x).nonempty
  have hcount : ∀ x, (lift '' (π ⁻¹' {x})).Countable := by
    intro x
    apply (horbit (period x)).mono
    rintro _ ⟨y, hy, rfl⟩
    change π y = x at hy
    exact (hcomp y).trans (congrArg period hy)
  obtain ⟨g, ⟨hg, he⟩, unique⟩ :=
    kltDescent π lift (hclosed.isQuotientMap hπ hsurj) hcont
      (fun x => (hfib x).isPreconnected) hcount
  have hgq : ∀ x, q (g x) = period x := by
    intro x
    obtain ⟨y, rfl⟩ := hsurj x
    rw [he, hcomp]
  refine ⟨g, ⟨hg, he, hgq, ?_⟩, fun k hk => unique k ⟨hk.1, hk.2.1⟩⟩
  intro d
  simpa using finite_lift_fibres_on (id : X → X) Set.univ period q g
    (fun _ _ _ _ h => h) hperiod (fun x _ => hgq x) d

end Q478.Res
