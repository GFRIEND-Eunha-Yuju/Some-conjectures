import Q476.GrowthRootTest
import Q476.GrowthPrimitive
import Q476.GrowthComplexInterval
import Q476.GrowthBasisSearch

namespace Q476.Growth

open NumberField

variable {K : Type*} [Field K] [NumberField K] [DecidableEq K]

/-- Coordinates of one primitive element and its separated conjugates.
    The finite list for each basis element expresses it in the primitive element. -/
structure ConjugateGrid (t : RationalTable K) (u : BasisTable K) where
  θ : K
  ε : ℚ
  z : Fin t.rank → ℚ × ℚ
  coeff : Fin u.rank → List ℚ
  positive : 0 < ε
  apart : ∀ i j, i ≠ j → (4*ε)^2 < distSq (z i) (z j)
  small : ∀ i, rationalResidual (t.multiplication θ) (z i) < (ε^t.rank)^2
  equal : ∀ j, evalList (coeff j) θ = (u.table j : K)

def findGrid (t : RationalTable K) (u : BasisTable K) : ConjugateGrid t u := by
  letI : Encodable K := fieldEncodable t.table t.valid
  let Trial := K × ℚ × (Fin t.rank → ℚ × ℚ) × (Fin u.rank → List ℚ)
  let test : Trial → Prop := fun a =>
    0 < a.2.1 ∧
    (∀ i j, i ≠ j → (4*a.2.1)^2 < distSq (a.2.2.1 i) (a.2.2.1 j)) ∧
    (∀ i, rationalResidual (t.multiplication a.1) (a.2.2.1 i) < (a.2.1^t.rank)^2) ∧
    ∀ j, evalList (a.2.2.2 j) a.1 = (u.table j : K)
  letI : DecidablePred test := fun _ => by unfold test; infer_instance
  have existsGrid : ∃ a, test a := by
    obtain ⟨θ, separator⟩ := exists_separator K
    let e : Fin t.rank ≃ (K →+* ℂ) :=
      (Fintype.equivFinOfCardEq ((NumberField.Embeddings.card K ℂ).trans t.rank_eq.symm)).symm
    obtain ⟨ε, z, positive, apart, small⟩ := separate_boxes
      (fun w => (t.polynomial θ).eval w) (t.polynomial θ).continuous
      (fun i => e i θ) (separator.comp e.injective) (fun i => t.root θ (e i))
    have represent : ∀ j, ∃ p, evalList p θ = (u.table j : K) := by
      intro j
      obtain ⟨q, hq⟩ := separator_polynomial separator (u.table j : K)
      obtain ⟨p, hp⟩ := exists_evalList q θ
      exact ⟨p, hp.trans hq⟩
    choose coeff equal using represent
    refine ⟨(θ, ε, z, coeff), positive, ?_, ?_, equal⟩
    · intro i j hij
      exact (lt_distSq (u := z i) (v := z j) (r := 4*ε) (by positivity)).mpr
        (by simpa only [Rat.cast_mul, Rat.cast_ofNat] using apart i j hij)
    · intro i
      exact (t.residual_iff θ (z i) ε).mpr (small i)
  let a := Encodable.choose existsGrid
  have h : test a := Encodable.choose_spec existsGrid
  exact ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Q476.Growth
