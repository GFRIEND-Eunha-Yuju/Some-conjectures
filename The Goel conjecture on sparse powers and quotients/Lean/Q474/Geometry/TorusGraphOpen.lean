import Q474.Geometry.TorusPatchTests
import Q474.Geometry.TorusGraphGeneric
import Q474.Geometry.TorusOrbit

/-! A semidecidable relation on the finite codes of two patches. The
result is a principal open with actual lifts at every positive orbit hit. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Transcendence.Effective AddMonoidAlgebra
open OAI.NumberTheory.Vojta.Geometry (Birat)

namespace Q474.Geometry

noncomputable section
variable {K α : Type} [Field K] [Fintype α]
    {X Y W : Scheme.{0}} {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {a : K} {E : List Poly}
    {e : EqPatch} {cut : Poly}

def torusGraphOpen {m : ℕ} (s : List (MvPolynomial (Bool × α) K))
    (a : K) (target graph : List Poly) (cut : Poly) (n : ℕ)
    (u : Fin m → MvPolynomial (Bool × α) K) (d : MvPolynomial (Bool × α) K) : Prop :=
  torusPatchTests s a target u ∧
    ∃ v : Fin n → Polynomial (MvPolynomial (Bool × α) K), ∃ inverse,
      graphTests a graph cut (torusNodeIdeal s) d u v inverse

theorem semi_torus_graph_open :
    Can (ALL (α K : Type) [Fintype α] [Field K] [CharZero K] [ERep α] [ERep K],
      enumField K ⟶ₑ finData α ⟶ₑ
      INPUT (s : List (MvPolynomial (Bool × α) K)) (m n : ℕ)
        (a : K) (target graph : List Poly) (cut : Poly)
        (u : Fin m → MvPolynomial (Bool × α) K) (d : MvPolynomial (Bool × α) K),
        semi (torusGraphOpen s a target graph cut n u d)) := by
  eff_intro' α K s m n a target graph cut u d
  eff_have : enumerate (MvPolynomial (Bool × α) K)
  · eff_change enumerate (AddMonoidAlgebra K ((Bool × α) →₀ ℕ))
    eff
  unfold torusGraphOpen
  eff_apply can_semi_and
  · eff_apply can_semi_of_decide
    eff_apply effective_torus_patch_tests α K s m a target u <;> eff
  · eff_intro _
    eff_apply can_semi_exists
    · eff
    eff_intro v
    eff_apply can_semi_exists
    · eff
    eff_intro inverse
    eff_apply can_semi_of_decide
    eff_apply effective_torus_graph_tests α K s m n a graph cut d u v inverse <;> eff

theorem torusGraphOpen.exists [IsIntegral W] [IsIntegral X] [IsIntegral Y]
    (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) [IsClosedImmersion i]
    (s : List (MvPolynomial (Bool × α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K α) s)
    (q : W ⟶ X) [IsDominant q] (hq : Set.range q ⊆ P.U)
    (hπ : q ≫ π = i ≫ Sp.map singleZeroRingHom)
    (hf : f ≫ π = ρ) (hbir : Birat f) (he : e.Encodes a P)
    (h : GraphEqs P Q f a E) (hcut : (Q.outside a cut : Set Y).Nonempty) :
    ∃ u : Fin P.n → MvPolynomial (Bool × α) K,
      (∀ {L : Type} [Field L] (z : W.pt L),
        P.ev (q.pt z) = fun j => (i.pt z).toRingHom (torusPresentation K α (u j))) ∧
      ∃ d, torusGraphOpen s a e.2 E cut Q.n u d := by
  obtain ⟨u, hu, d, hv⟩ := torus_graph_generic i s hi q hq hπ hf hbir h cut hcut
  refine ⟨u, hu, d, torus_patch_test_generic i s hi he u (q.pt W.ptFn) ?_ ?_
    (torus_patch_generic i q P u hu), hv⟩
  · rw [← Scheme.pt.pt_comp, hπ, Scheme.Hom.pt_ptFn_sp]
    rfl
  · rw [Scheme.pt.support_pt]
    exact hq (Set.mem_range_self _)

theorem torusGraphOpen.orbit [CharZero K]
    (s : List (MvPolynomial (Bool × Option α) K))
    (hf : f ≫ π = ρ) (he : e.Encodes a P) (h : GraphEqs P Q f a E)
    (u : Fin P.n → MvPolynomial (Bool × Option α) K)
    (d : MvPolynomial (Bool × Option α) K)
    (ht : torusGraphOpen s a e.2 E cut Q.n u d)
    (g : α → K) (hg : ∀ i, g i ≠ 0) :
    let z := fun m => torusEvaluation (orbitTuple g hg m)
    torusPresentation K (Option α) d ∉ nodeRadical (torusPresentation K (Option α)) s ∧
      ∀ m, nodeHit (torusPresentation K (Option α)) z s m →
        z m (torusPresentation K (Option α) d) ≠ 0 →
          ∃ y : Y.pt K, ρ.pt y = Sp.pt (RingHom.id K) ∧ y.support ∈ Q.outside a cut ∧
            (f.pt y).support ∈ P.U ∧
            P.ev (f.pt y) = fun j => z m (torusPresentation K (Option α) (u j)) := by
  intro z
  obtain ⟨hp, v, inverse, hv⟩ := ht
  refine ⟨hv.1, ?_⟩
  intro m hm hd
  have hz (c) : z m (single 0 c) = algebraMap K K c := by
    simp [z, torusEvaluation_single]
  obtain ⟨x, hx, hxP, hc⟩ := torus_patch_test_lift s he u hp z m hz hm
  obtain ⟨y, hy, hyQ⟩ := torus_graphTests_lift s hf h cut d u v inverse hv z m hz hm hd x hx hxP hc
  refine ⟨y, ?_, hyQ, by rw [hy]; exact hxP, by rw [hy]; exact hc⟩
  rw [← hf, Scheme.pt.pt_comp, hy, hx]
  rfl

end
end Q474.Geometry
