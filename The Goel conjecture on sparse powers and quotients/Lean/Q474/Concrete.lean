import Q474.Upstream
import Q474.Isolation
import Q474.Counter.ConcreteOrder

namespace Q474
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta (Input Cut)
open OAI.NumberTheory.EffectiveVojta.Solvers
open Finset
attribute [local instance] FieldOfDefinition.num

set_option synthInstance.maxSize 1000 in
/-- The exact excluded sets and height inequality for the two calls. -/
theorem two_bounds :
    ∃ f : Input →. Cut × ℤ, Partrec f ∧
      ∀ (P Q : Problem), ∃ (a : P.K) (b : Q.K) (u v : Input) (e d : Cut) (C D : ℤ)
        (p : OAI.NumberTheory.EffectiveVojta.Patch P.π)
        (q : OAI.NumberTheory.EffectiveVojta.Patch Q.π),
        P.Encoded a u ∧ Q.Encoded b v ∧
        (e,C) ∈ f u ∧ (d,D) ∈ f v ∧ 0 < C ∧ 0 < D ∧
        P.patches[e.1]? = some p ∧ Q.patches[d.1]? = some q ∧
        IsClosed (P.exception a p e.2) ∧ P.exception a p e.2 ≠ Set.univ ∧
        IsClosed (Q.exception b q d.2) ∧ Q.exception b q d.2 ≠ Set.univ ∧
        P.Correct (P.exception a p e.2) C ∧ Q.Correct (Q.exception b q d.2) D := by
  obtain ⟨f,hf,h⟩ := simultaneous_solver
  refine ⟨f,hf,?_⟩
  intro P Q
  obtain ⟨a,b,u,v,e,d,C,D,hu,hv,he,hd,hC,hD,hP,hQ⟩ := h P Q
  obtain ⟨p,hp,hpc,hpn,hpcor⟩ := hP
  obtain ⟨q,hq,hqc,hqn,hqcor⟩ := hQ
  exact ⟨a,b,u,v,e,d,C,D,p,q,hu,hv,he,hd,hC,hD,hp,hq,hpc,hpn,hqc,hqn,hpcor,hqcor⟩

theorem apply_bound (P : Problem) (Z : Set P.X) (C : ℤ) (h : P.Correct Z C)
    (x : AlgPt P.π) (hx : supp x.val ∉ Z) (hn : supp x.val ∉ P.D.support)
    (F : FieldOfDefinition x) (hf : Module.finrank P.K F.F ≤ P.b)
    (y : P.Y.pt (AlgebraicClosure P.K)) (hy : y.hom ≫ P.f = x.val)
    (main contact error auxiliary constant : ℝ)
    (hm : main ≤ P.hKD.height y) (hc : P.contact.count ⟨F.desc.val⟩ ≤ contact)
    (ha : (P.ε : ℝ) * P.hA.height y ≤ error * auxiliary)
    (hd : normalizedLogDiscriminant F.F + (C : ℝ) ≤ constant) :
    main ≤ contact + error * auxiliary + constant := by
  have hv := (h x hx hn F hf).2 y hy
  linarith only [hv, hm, hc, ha, hd]

open IsDedekindDomain

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]

/-- At good places the integer valuations agree with their natural parts.
No assumption about their signs is imposed at the discarded places. -/
theorem place_isolation {ι : Type*} [DecidableEq ι] [Fintype ι]
    (V : Finset (HeightOneSpectrum R)) (f : ι → K)
    (weight : HeightOneSpectrum R → ℝ) (i : ι)
    (hw : ∀ v ∈ V, 0 ≤ weight v)
    (hint : ∀ v ∈ V, ∀ j, v.valuation K (f j) ≤ 1)
    (remainder totalHeight height cost losses : ℝ)
    (hr : 0 ≤ remainder)
    (hpart : height ≤ (∑ v ∈ V, (((Counter.placeOrder v K).ord (f i)).toNat : ℝ)
      * weight v) + remainder)
    (hfull : (∑ v ∈ V, ((∑ j, ((Counter.placeOrder v K).ord (f j)).toNat : ℕ) : ℝ)
      * weight v) + remainder ≤ totalHeight + cost)
    (hglobal : totalHeight ≤
      (∑ v ∈ V, if 0 < ∑ j, ((Counter.placeOrder v K).ord (f j)).toNat
        then weight v else 0) + losses)
    (hgap : 2 * (losses + cost) < height) :
    ∃ v ∈ V, (Counter.placeOrder v K).ord (f i) = 1 ∧
      ∀ j, j ≠ i → (Counter.placeOrder v K).ord (f j) = 0 := by
  obtain ⟨v,hv,_,ho,hrs⟩ := Counting.isolate univ V
    (fun v j => ((Counter.placeOrder v K).ord (f j)).toNat) weight
    (fun _ => true) i (mem_univ _) hw remainder totalHeight height cost losses
    hr hpart hfull (by simpa using hglobal) hgap
  have hp (j : ι) := Counter.placeOrder_nonneg_of_integral v (hint v hv j)
  refine ⟨v,hv,?_,?_⟩
  · have := hp i
    omega
  · intro j hj
    have := hp j
    have hzero := hrs j (mem_univ _) hj
    omega

end Q474
