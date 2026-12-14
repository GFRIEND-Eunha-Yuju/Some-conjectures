import Q476.CurveAutomorphism
import Q476.CurveAffineExact
import Q476.AlgoReturnGeometry

/-! An affine verifier requiring just a decidable, enumerated algebraic
closure. It uses no height oracle or coordinate projection as input. -/

namespace Q476.CurveExactCheck

open Q476.Algo Q476.CurveBranchSearch Q476.CurveAffineCheck
open AlgebraicCurve AlgebraicCurve.SemilinearAut Filter

variable {L : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}

def verifier : Verifier L d where
  check charts j r C H x m N :=
    match Encodable.decode (α := Certificate L d) m with
    | none => false
    | some (a,b,z,S,R) => CurveAffineExact.check a b z S N &&
        CurveRelationCheck.check charts j r C H x point (graph a b) R z S
  safe charts j r C H x p inside run project m N h := by
    cases eq : Encodable.decode (α := Certificate L d) m with
    | none => simp [eq] at h
    | some q =>
      obtain ⟨a,b,z,S,R⟩ := q
      simp only [eq, Bool.and_eq_true] at h
      have force := CurveRelationCheck.sound charts j r C H x p inside run project point
        point_injective (graph a b) (Option.map fun w => a * w + b)
        (fun w => (holds_graph a b w _).mpr rfl) R z S h.2
      exact fun n hn hit => CurveAffineExact.safe a b z S N h.1 n hn (force n hit)

theorem submitted (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d) (a b : L) (z : Option L)
    (S : List (Option L)) (R : DNF (Fin d ⊕ Fin 2) L) (ha : a ≠ 0)
    (injective : Function.Injective (fun n : ℕ => (Option.map (fun y => a * y + b))^[n] z))
    (valid : CurveRelationCheck.check charts j r C H x point (graph a b) R z S = true) :
    ∃ m N, verifier.check charts j r C H x m N = true := by
  obtain ⟨N, escape⟩ := CurveAffineExact.complete a b z S ha injective
  refine ⟨Encodable.encode ((a, b, z, S, R) : Certificate L d), N, ?_⟩
  simp only [verifier, Encodable.encodek, escape, valid, Bool.and_self]

variable {F : Type*} [Field F] [Algebra L F] [IsCurveOver L F] [Algebra.EssFiniteType L F]

theorem complete_nonelliptic (C H : DNF (Fin d) L)
    (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (S : Set (NormalPoint L d)) (g : ReturnGeometry C H charts j r S)
    (σ : F ≃ₐ[L] F) (genus : genusFF L F ≠ 1)
    (ν : Place L F → NormalPoint L d)
    (image : ∀ x : NormalPoint L d, DNF.Holds C x.val ↔ ∃ v, ν v = x)
    (fibers : ∀ x, Set.Finite {v | ν v = x})
    (a : Fin d → F) (gen : IntermediateField.adjoin L (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ v : Place L F in cofinite, v.HasValue (a i) ((ν v).val i))
    (next : ∀ v p, partialIterate (projectiveStep charts) j (ν v) = some p →
      ν ((ofAlgAut σ)⁻¹ • v) = p) :
    verifier.Complete charts j r C H := by
  intro notWhole x injective hx run
  obtain ⟨v₀, start⟩ := (image _).mp hx
  let u := fun v : Place L F => (ofAlgAut σ)⁻¹ • v
  have lift (n : ℕ) : ν (u^[n] v₀) = x n := by
    induction n with
    | zero => exact start
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact next (u^[n] v₀) (x (n + 1)) (by rw [ih]; exact run n)
  have inj : Function.Injective (fun n : ℕ => u^[n] v₀) := by
    intro i k h
    exact injective ((lift i).symm.trans ((congrArg ν h).trans (lift k)))
  obtain ⟨t, α, β, ha, ht, finite, semi⟩ := CurveGenusZeroAut.affine_projection σ genus
  obtain ⟨R, hR⟩ := CurveAutomorphism.affine_graph ν C image fibers
    (CurveRationalGraph.represented_of_coordinates ν a gen coords) t ht
  obtain ⟨targets, valid⟩ := CurveRelationCheck.realize charts j r C H point point_injective
    (graph α β) (Option.map (fun y => α * y + β)) (holds_graph α β)
    ν u (CurvePlaceProjection.eval t) next semi R hR
    (CurveAutomorphism.finite_pullback charts r C H ν image fibers
      (g.finite_target notWhole)) v₀
  rw [start] at valid
  refine submitted charts j r C H (x 0) α β _ targets R ha ?_ valid
  exact projection_injective _ inj _ finite (Option.map (fun y => α * y + β))
    (fun n => by rw [Function.iterate_succ_apply']; exact semi _)

end Q476.CurveExactCheck
