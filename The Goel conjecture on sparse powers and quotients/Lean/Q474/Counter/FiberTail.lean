import Q474.Counter.PatchCut
import Q474.Counter.OrbitAP
import Q474.Counter.FiberBound

open Q474.Geometry Q474.Decision.FieldCode
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
namespace Q474.Counter

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {n k : ℕ} {X Y : SchFT K} {A D : Set Y.X}

set_option maxHeartbeats 2000000 in
theorem patchGraphTail_of_fibers (e : K ≃+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l d P C B : ℕ)
    (r : (Bool × Option α) ≃ Fin k) (t : (orbitAP K r).obj ⟶ X) (q : Y ⟶ X)
    (first : Homogeneous Y.π A) (second : Homogeneous Y.π D)
    {us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K)}
    {vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)}
    (hu : ∀ j, FiberChart (orbitAP K r) t q first.embedding j (us j))
    (hv : ∀ j, FiberChart (orbitAP K r) t q second.embedding j (vs j))
    (hb : PatchBound P us first.equations 1)
    (hc : PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i))))
    (hz : ∀ m : ℕ, B < m → ∀ j, torusEvaluation (orbitTuple g hg m) (p j) ≠ 0)
    (h : ∀ m : ℕ, B < m → ∀ z : (orbitAP K r).obj.X.pt L,
      (orbitAP K r).obj.π.pt z = Sp.pt e.toRingHom →
      (orbitAP K r).atPt z = patchOrbit e.toRingHom g hg m ∘ r.symm →
      ∃ x : Y.X.pt L, q.hom.pt x = t.hom.pt z ∧
        (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
          (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) ≤
          (l : ℝ) * Contact.count (π := Y.π) (D := A) (Sum.inr first) x +
            Contact.count (π := Y.π) (D := D) (Sum.inr second) x +
            ((l : ℝ) + 1) * (normalizedLogDiscriminant L + (1 / (d : ℝ)) *
              projectiveHeight (fun i : Option (Option α) =>
                i.elim 1 (fun j => (orbitTuple g hg m j : K)))) + C) :
    PatchGraphTail e g hg p l d P C B := by
  refine ⟨Y.X,Y.π,A,D,first,second,k,r,us,vs,hb,hc,?_⟩
  intro m hm
  obtain ⟨z,hbase,ht⟩ := orbitAP_point r e.toRingHom g hg m
  obtain ⟨x,hx,hbound⟩ := h m hm z hbase ht
  refine ⟨hz m hm,x,?_,fiber_chart_orbit first hu z x hbase ht hx,
    fiber_chart_orbit second hv z x hbase ht hx,hbound⟩
  rw [← q.pt_over,hx,t.pt_over,hbase,Sp.toRingHom_pt]

end Q474.Counter
