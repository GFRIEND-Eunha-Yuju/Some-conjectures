import Q474.Geometry.StratumFractions
import Q474.Geometry.TorusPresentation
import OAI.NumberTheory.EffectiveVojta.AffinePatch

/-! An affine patch containing the projected stratum has a tuple of
polynomial coordinates in the ambient torus presentation, simultaneously
at every extension-field point and at the generic point. -/

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.EffectiveVojta

namespace Q474.Geometry

variable {K α : Type} [Field K] [Fintype α] {X W : Scheme.{0}} {π : X ⟶ Sp K}

theorem torus_patch_coordinates (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    [IsClosedImmersion i] (q : W ⟶ X) (P : Patch π) (hq : Set.range q ⊆ P.U) :
    ∃ u : Fin P.n → MvPolynomial (Bool × α) K,
      ∀ {L : Type} [Field L] (z : W.pt L),
        P.ev (q.pt z) = fun j => (i.pt z).toRingHom (torusPresentation K α (u j)) := by
  have : IsAffine W := (IsClosedImmersion.isAffine_surjective_of_isAffine i).1
  have hc (j : Fin P.n) : ∃ r : MvPolynomial (Bool × α) K,
      ∀ {L : Type} [Field L] (z : W.pt L),
        (q.pt z).eval (P.z j) = (i.pt z).toRingHom (torusPresentation K α r) := by
    obtain ⟨s, hs⟩ := Scheme.RegOn.exists_section (X := W) (U := ⊤)
      (s := q.rawMap (P.z j)) (fun w _ => Scheme.RegAt.map q w (P.reg j _ (hq ⟨w, rfl⟩)))
    obtain ⟨r, hr⟩ := closed_stratum_coordinate i s
    obtain ⟨r, rfl⟩ := torusPresentation_surjective K α r
    refine ⟨r, ?_⟩
    intro L _ z
    rw [← hr z, Scheme.pt.eval_pt]
    change z.eval _ = (W.toSpecΓ.pt z).toRingHom s
    rw [← Scheme.Hom.eval_spCoord]
    apply congrArg z.eval
    funext w
    exact (hs w trivial).symm.trans (Scheme.Hom.spCoord_toSpecΓ s w).symm
  choose u hu using hc
  refine ⟨u, ?_⟩
  intro L _ z
  exact funext fun j => hu j z

theorem torus_patch_generic [IsIntegral W] (i : W ⟶ Sp (AddMonoidAlgebra K (α → ℤ)))
    (q : W ⟶ X) (P : Patch π) (u : Fin P.n → MvPolynomial (Bool × α) K)
    (hu : ∀ {L : Type} [Field L] (z : W.pt L),
      P.ev (q.pt z) = fun j => (i.pt z).toRingHom (torusPresentation K α (u j))) :
    P.ev (q.pt W.ptFn) = fun j => i.spFn (torusPresentation K α (u j)) := by
  rw [hu, i.pt_ptFn_sp, Sp.toRingHom_pt]

end Q474.Geometry
