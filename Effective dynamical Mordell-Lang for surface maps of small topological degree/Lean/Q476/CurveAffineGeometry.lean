import Q476.CurveAffineCheck
import Q476.CurveGenusZeroAut
import Q476.CurveProjectedSolve

/-! Existence of a finite check for a nonrepeating automorphism orbit.
Riemann--Roch is used only in the termination proof. -/

namespace Q476.CurveAffineCheck

open Q476.Algo AlgebraicCurve AlgebraicCurve.SemilinearAut

theorem projection_injective {V Z : Type*} (v : ℕ → V) (inj : Function.Injective v)
    (t : V → Z) (fibers : ∀ z, Set.Finite {w | t w = z})
    (f : Z → Z) (law : ∀ n, t (v (n + 1)) = f (t (v n))) :
    Function.Injective (fun n : ℕ => f^[n] (t (v 0))) := by
  classical
  have orbit (n : ℕ) : t (v n) = f^[n] (t (v 0)) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [law, ih, Function.iterate_succ_apply']
  by_contra h
  obtain ⟨p, d, hd, rep⟩ := exists_repeat_of_not_injective _ h
  have next (m n : ℕ) (e : f^[m] (t (v 0)) = f^[n] (t (v 0))) :
      f^[m + 1] (t (v 0)) = f^[n + 1] (t (v 0)) := by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e]
  have visits (k : ℕ) : t (v (p + d * k)) ∈ ({t (v p)} : Finset Z) := by
    rw [Finset.mem_singleton, orbit (p + d * k), orbit p]
    exact repeat_periodic _ next p d rep 0 k
  obtain ⟨a, b, hlt, eq⟩ :=
    CurveProjectedSolve.repeat_of_progression v t fibers _ p d hd visits
  exact hlt.ne (inj eq)

variable {L F : Type*} [Field L] [DecidableEq L] [CharZero L] [Encodable L]
  [IsAlgClosed L] [Algebra ℚ L] [Algebra.IsAlgebraic ℚ L] {d : ℕ}
  [Field F] [Algebra L F] [IsCurveOver L F] [Algebra.EssFiniteType L F]

theorem of_places (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : ℕ → NormalPoint L d)
    (injective : Function.Injective x)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1)))
    (code : Lˣ → ℕ) (accurate : CurveAffineEscape.Accurate code)
    (c : L →+ ℚ) (hc : c 1 ≠ 0)
    (σ : F ≃ₐ[L] F) (genus : genusFF L F ≠ 1)
    (ν : Place L F → NormalPoint L d) (v₀ : Place L F) (start : ν v₀ = x 0)
    (next : ∀ v p, partialIterate (projectiveStep charts) j (ν v) = some p →
      ν ((ofAlgAut σ)⁻¹ • v) = p)
    (image : ∀ t : F, Transcendental L t → ∃ R : DNF (Fin d ⊕ Fin 2) L,
      ∀ P : NormalPoint L d, ∀ y : Fin 2 → L,
        DNF.Holds R (Sum.elim P.val y) ↔
          ∃ v, ν v = P ∧ point (CurvePlaceProjection.eval t v) = y)
    (finite : Set.Finite {v | ∃ p, partialIterate (projectiveStep charts) r (ν v) = some p ∧
      DNF.Holds H p.val}) :
    ∃ m N, check charts j r C H (x 0) code c m N = true := by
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
  obtain ⟨t, a, b, ha, ht, fibers, semi⟩ := CurveGenusZeroAut.affine_projection σ genus
  obtain ⟨R, hR⟩ := image t ht
  obtain ⟨S, valid⟩ := CurveRelationCheck.realize charts j r C H point point_injective
    (graph a b) (Option.map (fun y => a * y + b)) (holds_graph a b)
    ν u (CurvePlaceProjection.eval t) next semi R hR finite v₀
  rw [start] at valid
  refine complete charts j r C H (x 0) code accurate c hc a b _ S R ha ?_ valid
  exact projection_injective _ inj _ fibers (Option.map (fun y => a * y + b))
    (fun n => by rw [Function.iterate_succ_apply']; exact semi _)

end Q476.CurveAffineCheck
