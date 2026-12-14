import Q476.GeomImageBound
import Q476.GeomPossible
import Q476.GeomPairClosed
import Q476.GeomGenericLift

/-! Recover a return component from its dense affine chart and the
generic points of its source and image. -/

namespace Q476.GeomActiveBuild

open Algo GeomFunctionField GeomProjection GeomChartField
open MvPolynomial
open scoped Q476.Algo.Zariski Pointwise

universe u
variable {L : Type u} [Field L] {M : Type*} [Field M] [Algebra L M] {d : ℕ}

theorem field_span (x : Fin d → M) :
    functionField (Submodule.span L (Set.range x)) = IntermediateField.adjoin L (Set.range x) := by
  apply le_antisymm
  · apply functionField_le_iff.mpr
    exact Submodule.span_le.mpr (IntermediateField.subset_adjoin L (Set.range x))
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    exact (functionField_le_iff.mp (le_refl _)) (Submodule.subset_span hz)

theorem distinct (x y : NormalPoint L d) (hne : y ≠ x) :
    ∃ i j, x.val i * y.val j ≠ x.val j * y.val i := by
  by_contra! h
  obtain ⟨i,hi,before⟩ := x.property
  obtain ⟨j,hj,prior⟩ := y.property
  have eq : i = j := by
    have e := h i j
    rw [hi,hj,one_mul] at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · rw [prior i lt,mul_zero] at e
      exact (one_ne_zero e).elim
    · rfl
    · rw [before j gt,zero_mul] at e
      exact (one_ne_zero e).elim
  subst j
  apply hne
  apply Subtype.ext
  funext j
  simpa [hi,hj] using h i j

theorem build [DecidableEq L] {t : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) L)} {components : Fin t → DNF (Fin d) L}
    (g : ProjectiveLoci charts components) (N Δ b : ℕ)
    (Z : Set (NormalPoint L d)) (X : Set (NormalPoint L d))
    (leg : Z ⊆ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) N)
    (irr : IsPreirreducible (Set.univ : Set Z))
    (sub : X ⊆ Z) (dense : DenseRange (Set.inclusion sub))
    (i j : Fin d) (unit : ∀ x ∈ X, x.val i = 1 ∧ ((definedValue charts)^[N] x).val j = 1)
    (u v : Fin d → M) (hu : u i = 1) (hv : v j = 1)
    (hM : Algebra.trdeg L M = 1) (gen : IntermediateField.adjoin L (Set.range u) = ⊤)
    (rel : ∀ p : MvPolynomial (Fin d ⊕ Fin d) L,
      aeval (Sum.elim u v) p = 0 ↔ ∀ x : X,
        eval (Sum.elim x.val.val ((definedValue charts)^[N] x.val).val) p = 0)
    (upper : ∀ n : ℕ, (Module.finrank L ↥((Submodule.span L (Set.range v))^n) : ℝ) ≤
      Δ * (n : ℝ) + Δ)
    (rank : Submodule.span L (Set.range v) = 1 ∨
      0 < Module.finrank (IntermediateField.adjoin L (Set.range v)) M ∧
      Module.finrank (IntermediateField.adjoin L (Set.range v)) M ≤
        b ^ GeomReturnGraph.length d Δ) :
    ∃ G : GeomInverse.Component.{u,u,u} d Δ b L, ∀ z ∈ Z,
      ∃ w, G.x w = z.val ∧ G.y w = ((definedValue charts)^[N] z).val := by
  let y := fun z : NormalPoint L d => ((definedValue charts)^[N] z).val
  let coords := fun (a : Fin d ⊕ Fin d) (x : X) => Sum.elim x.val.val (y x.val) a
  obtain ⟨η,hη,he⟩ := GeomGenericLift.exists_embedding coords (Sum.elim u v) rel
  have hx (l : Fin d) : (fun z : X => z.val.val l) ∈ B coords :=
    (coord coords (Sum.inl l)).property
  have hy (l : Fin d) : (fun z : X => y z.val l) ∈ B coords :=
    (coord coords (Sum.inr l)).property
  have hU : Submodule.span L (Set.range u) =
      Submodule.span L (Set.range fun l : Fin d => η ⟨fun z : X => z.val.val l,hx l⟩) :=
    congrArg (fun w => Submodule.span L (Set.range w))
      (funext fun l => (he (Sum.inl l)).symm)
  have hV : Submodule.span L (Set.range v) =
      Submodule.span L (Set.range fun l : Fin d => η ⟨fun z : X => y z.val l,hy l⟩) :=
    congrArg (fun w => Submodule.span L (Set.range w))
      (funext fun l => (he (Sum.inr l)).symm)
  let order := GeomPossible.monomialOrder
    (Sigma (GeomGraphLinear.PadIndex (Fin d)) ⊕ Fin d)
  have image := GeomImageBound.image_bound (fun z : X => y z.val) order
    (B coords) hy η hη hM _ hV Δ (b ^ GeomReturnGraph.length d Δ)
    upper (by rw [field_span]; exact rank)
  have left : (1 : M) ∈ Submodule.span L (Set.range u) :=
    Submodule.subset_span ⟨i,hu⟩
  have right : (1 : M) ∈ Submodule.span L (Set.range v) :=
    Submodule.subset_span ⟨j,hv⟩
  let G := GeomBuildInverse.build_of_trdeg d Δ b (Set.inclusion sub)
    (fun z : Z => z.val.val) (fun z : Z => y z.val)
    j (fun z => (unit z.val z.property).2.trans_ne one_ne_zero) dense
    (fun z => normalPoint_ne_zero z.val)
    (fun z => normalPoint_ne_zero ((definedValue charts)^[N] z.val))
    (fun z w h => Or.inl (distinct z.val w.val (fun e => h (Subtype.ext e))))
    irr (GeomPairClosed.closed g N Subtype.val continuous_subtype_val
      (fun z => leg z.property)) order (B coords) hx hy η hη hM _ _ hU hV
    left right ((field_span u).trans gen) image
  exact ⟨G, fun z hz => ⟨⟨z,hz⟩,rfl,rfl⟩⟩

end Q476.GeomActiveBuild
