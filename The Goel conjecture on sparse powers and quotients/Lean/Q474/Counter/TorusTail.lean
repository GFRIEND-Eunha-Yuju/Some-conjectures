import Q474.Counter.FiberTail
import Q474.Counter.OrbitIso

open Q474.Geometry Q474.Decision.FieldCode AddMonoidAlgebra
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta.Solvers
open OAI.NumberTheory.Vojta OAI.NumberTheory.Transcendence.Arith
open scoped Classical NumberField
namespace Q474.Counter

variable {K L α : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Fintype α]
    {n k : ℕ} {X Y : SchFT K} {A D : Set Y.X}
local notation "T" => Sp (AddMonoidAlgebra K (Option α → ℤ))

noncomputable def orbitInclusion (r : (Bool × Option α) ≃ Fin k)
    (j : T ⟶ X.X) (hj : j ≫ X.π = Sp.map singleZeroRingHom) :
    (orbitAP K r).obj ⟶ X where
  hom := (orbitIso K r).hom ≫ j
  «over» := by rw [Category.assoc,hj,orbitIso_over]

theorem orbit_fiber_vanishes (r : (Bool × Option α) ≃ Fin k)
    (j : T ⟶ X.X) (hj : j ≫ X.π = Sp.map singleZeroRingHom) (q : Y ⟶ X)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ))
    (hs : ∀ (F : Type) [Field F] (z : (T).pt F) (y : Y.X.pt F),
       q.hom.pt y = j.pt z → y.support ∈ D → ∃ i, z.toRingHom (p i) = 0)
    (F : Type) [Field F] (z : (orbitAP K r).obj.X.pt F) (y : Y.X.pt F)
    (hy : q.hom.pt y = (orbitInclusion r j hj).hom.pt z) (hd : y.support ∈ D) :
    (MvPolynomial.rename r (torusPolynomial (∏ i, p i))).eval₂
      ((orbitAP K r).obj.π.pt z).toRingHom ((orbitAP K r).atPt z) = 0 := by
  rw [← orbitIso_eval,torusPresentation_polynomial,map_prod]
  obtain ⟨i,hi⟩ := hs F ((orbitIso K r).hom.pt z) y (by
    rw [← Scheme.pt.pt_comp]
    exact hy) hd
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

set_option maxHeartbeats 2400000 in
theorem patchGraphTail_of_torus (e : K ≃+* L) (g : α → K) (hg : ∀ i, g i ≠ 0)
    (p : Fin n → AddMonoidAlgebra K (Option α → ℤ)) (l d P C B : ℕ)
    (r : (Bool × Option α) ≃ Fin k) (j : T ⟶ X.X)
    (hj : j ≫ X.π = Sp.map singleZeroRingHom) (q : Y ⟶ X)
    (first : Homogeneous Y.π A) (second : Homogeneous Y.π D)
    {us : Fin first.embedding.n → List (MvPolynomial (Fin k ⊕ Fin first.embedding.n) K)}
    {vs : Fin second.embedding.n → List (MvPolynomial (Fin k ⊕ Fin second.embedding.n) K)}
    (hu : ∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q first.embedding i (us i))
    (hv : ∀ i, FiberChart (orbitAP K r) (orbitInclusion r j hj) q second.embedding i (vs i))
    (hb : PatchBound P us first.equations 1)
    (hc : PatchBound P vs second.equations (MvPolynomial.rename r (torusPolynomial (∏ i, p i))))
    (hz : ∀ m : ℕ, B < m → ∀ i, torusEvaluation (orbitTuple g hg m) (p i) ≠ 0)
    (h : ∀ m : ℕ, B < m → ∃ x : Y.X.pt L,
      q.hom.pt x = j.pt ((torusOrbit g hg m).map e.toRingHom) ∧
      (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
        (torusOrbit g hg m).toRingHom (single u.val 1))) ≤
          (l : ℝ) * Contact.count (π := Y.π) (D := A) (Sum.inr first) x +
            Contact.count (π := Y.π) (D := D) (Sum.inr second) x +
            ((l : ℝ) + 1) * (normalizedLogDiscriminant L + (1 / (d : ℝ)) *
              projectiveHeight (fun i : Option (Option α) =>
                i.elim 1 (fun u => (torusOrbit g hg m).toRingHom
                  (single (Pi.basisFun ℤ (Option α) u) 1)))) + C) :
    PatchGraphTail e g hg p l d P C B := by
  refine patchGraphTail_of_fibers e g hg p l d P C B r (orbitInclusion r j hj) q
    first second hu hv hb hc hz ?_
  intro m hm z hbase ht
  obtain ⟨x,hx,hh⟩ := h m hm
  refine ⟨x,?_,?_⟩
  · change q.hom.pt x = ((orbitIso K r).hom ≫ j).pt z
    rw [Scheme.pt.pt_comp,orbitIso_orbit r e.toRingHom g hg m z hbase ht,hx]
  · have he : (∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
        (m : L) ^ u.val none * e (∏ j, g j ^ u.val (some j)) ^ m)) =
        ∑ i, projectiveHeight (fun u : ↥(p i).coeff.support =>
          (torusOrbit g hg m).toRingHom (single u.val 1)) :=
      Finset.sum_congr rfl (fun i _ => orbitIso_height e.toRingHom g hg m
        (Nat.zero_lt_of_lt hm) (p i).coeff.support)
    rw [he]
    simpa only [torusOrbit,Sp.toRingHom_pt,torusEvaluation_basis] using hh

end Q474.Counter
