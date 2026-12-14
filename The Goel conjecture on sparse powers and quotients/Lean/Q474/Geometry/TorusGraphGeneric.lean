import Q474.Geometry.TorusGraphLift
import Q474.Geometry.TorusPatch
import OAI.NumberTheory.Vojta.Geometry.Birational.ResolutionCriteria

/-! Construct the generic graph certificate from the dominant projection
of the closed stratum and the birational model. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta
open AddMonoidAlgebra OAI.NumberTheory.Vojta.Geometry

namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α]
    {X Y W : Scheme.{0}} [IsIntegral X] [IsIntegral Y] [IsIntegral W]
    {π : X ⟶ Sp K} {ρ : Y ⟶ Sp K}
    {P : Patch π} {Q : Patch ρ} {f : Y ⟶ X} {a : K} {E : List Poly}

theorem birat_generic_lift (q : W ⟶ X) [IsDominant q]
    (hf : Birat f) (V : Y.Opens) (hV : (V : Set Y).Nonempty) :
    ∃ y : Y.pt W.Fn, f.pt y = q.pt W.ptFn ∧ y.support ∈ V := by
  have := hf.isDominant
  let e := RingEquiv.ofBijective f.mapFn hf.bijective_mapFn
  let σ := q.mapFn.comp e.symm.toRingHom
  refine ⟨Y.ptFn.map σ, ?_, ?_⟩
  · have he : σ.comp f.mapFn = q.mapFn :=
      RingHom.ext fun t => congrArg q.mapFn (e.symm_apply_apply t)
    rw [Scheme.pt.pt_map, f.pt_ptFn, Scheme.pt.map_map, he, ← q.pt_ptFn]
  · rw [Y.ptFn.support_map, Y.support_ptFn]
    obtain ⟨w, hw⟩ := hV
    exact (genericPoint_specializes w).mem_open V.isOpen hw

theorem torus_graph_generic (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ))) [IsClosedImmersion i]
    (s : List (MvPolynomial (Bool × α) K))
    (hi : RingHom.ker i.spFn = nodeRadical (torusPresentation K α) s)
    (q : W ⟶ X) [IsDominant q] (hq : Set.range q ⊆ P.U)
    (hπ : q ≫ π = i ≫ Sp.map singleZeroRingHom)
    (hf : f ≫ π = ρ) (hbir : Birat f) (h : GraphEqs P Q f a E)
    (cut : Poly) (hcut : (Q.outside a cut : Set Y).Nonempty) :
    ∃ u : Fin P.n → MvPolynomial (Bool × α) K,
      (∀ {L : Type} [Field L] (z : W.pt L),
        P.ev (q.pt z) = fun j => (i.pt z).toRingHom (torusPresentation K α (u j))) ∧
      ∃ d, ∃ v : Fin Q.n → Polynomial (MvPolynomial (Bool × α) K), ∃ inverse,
        graphTests a E cut (torusNodeIdeal s) d u v inverse := by
  obtain ⟨u, hu⟩ := torus_patch_coordinates i q P hq
  obtain ⟨y, hy, hV⟩ := birat_generic_lift q hbir _ hcut
  refine ⟨u, hu, torus_graphTests_exists i s hi hf h cut u (q.pt W.ptFn) ?_ ?_
    (torus_patch_generic i q P u hu) y hy hV⟩
  · rw [← Scheme.pt.pt_comp, hπ, Scheme.Hom.pt_ptFn_sp]
    rfl
  · rw [Scheme.pt.support_pt]
    exact hq (Set.mem_range_self _)

end Q474.Geometry
