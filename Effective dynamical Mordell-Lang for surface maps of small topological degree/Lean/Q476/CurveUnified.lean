import Q476.CurveExactCheck
import Q476.CurveTailElliptic
import Q476.CurveGenericAssemble

/-! Combine the global affine, open affine, elliptic and expanding tests.
The same pair of search indices works for each inclusion. -/

namespace Q476.CurveBranchSearch.Verifier

open Q476.Algo

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] {d : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {C H : DNF (Fin d) L} {j r : ℕ}

theorem left (a b : Verifier L d) (ha : a.Complete charts j r C H) :
    (a.either b).Complete charts j r C H := by
  intro notWhole x inj first run
  obtain ⟨m,N,ok⟩ := ha notWhole x inj first run
  exact ⟨m,N, by simp only [either, ok, Bool.true_or]⟩

theorem right (a b : Verifier L d) (hb : b.Complete charts j r C H) :
    (a.either b).Complete charts j r C H := by
  intro notWhole x inj first run
  obtain ⟨m,N,ok⟩ := hb notWhole x inj first run
  exact ⟨m,N, by simp only [either, ok, Bool.or_true]⟩

end Q476.CurveBranchSearch.Verifier

namespace Q476.CurveUnified

open Q476.Algo Q476.CurveBranchSearch Q476.CurveGenericValues Q476.CurveTail
open Filter AlgebraicCurve

universe u

variable {L : Type u} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

def linear : Verifier L d := CurveExactCheck.verifier.either CurveTailAffine.verifier

variable (code : L → ℕ) (error : WeierstrassCurve L → ℕ)
  (accurate : CurveEllipticEscape.Accurate code error)

def automorphisms (proof : CurveEllipticEscape.Accurate code error) : Verifier L d :=
  linear.either (CurveTailElliptic.verifier code error proof)

def verifier (proof : CurveEllipticEscape.Accurate code error)
    (expanding : Verifier L d) : Verifier L d :=
  (automorphisms code error proof).either expanding

theorem linear_complete {F : Type*} [Field F] [Algebra L F]
    [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F ≃ₐ[L] F) (compat : Compatible E σ charts j)
    (genus : genusFF L F ≠ 1) (a : Fin d → F)
    (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) :
    linear.Complete charts j r C H :=
  Verifier.right _ _ (CurveGenericValues.affine g E σ compat genus a gen coords)

def OnProperEmbeddings (expanding : Verifier L d) : Prop :=
  ∀ (C H : DNF (Fin d) L) (charts : List (Fin d → PolyExpr (Fin d) L))
    (j r : ℕ) (surface : Set (NormalPoint L d))
    (g : ReturnGeometry C H charts j r surface)
    (F : Type u) [Field F] [Algebra L F] [IsCurveOver L F] [Algebra.EssFiniteType L F]
    (a : Fin d → F) (E : Evaluation L F (Points C)) (σ : F →ₐ[L] F),
    ¬ Function.Surjective σ →
    IntermediateField.adjoin L (Set.range a) = ⊤ →
    (∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P) →
    (∀ t, ∀ᶠ P in cofinite, E.value t (returned g P) = E.value (σ t) P) →
    expanding.Complete charts j r C H

end Q476.CurveUnified
