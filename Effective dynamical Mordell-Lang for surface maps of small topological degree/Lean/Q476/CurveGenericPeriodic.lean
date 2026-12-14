import Q476.CurveGenericAffine
import Q476.CurveGenusOneClass

namespace Q476.CurveGenericValues

open Q476.Algo Q476.CurveTail Q476.CurveBranchSearch Filter AlgebraicCurve

variable {L F X Y : Type*} [Field L] [Field F] [Algebra L F]
  [DecidableEq L] [CharZero L] [Encodable L] [IsAlgClosed L] {d : ℕ}
  {C H : DNF (Fin d) L} {charts : List (Fin d → PolyExpr (Fin d) L)}
  {j r : ℕ} {surface : Set (NormalPoint L d)}

theorem cofinite_comp {p : X → Prop} (h : ∀ᶠ x in cofinite, p x)
    (f : Y → X) (inj : Function.Injective f) :
    ∀ᶠ y in cofinite, p (f y) := by
  have finite : Set.Finite {x | ¬ p x} := h
  exact finite.preimage inj.injOn

theorem complete_periodic (v : Verifier L d) (g : ReturnGeometry C H charts j r surface)
    (E : Evaluation L F (Points C)) (σ : F ≃ₐ[L] F) (compat : Compatible E σ charts j)
    (a : Fin d → F)
    (coords : ∀ i, ∀ᶠ P : Points C in cofinite, P.val.val i = E.value (a i) P)
    (hσ : σ ^ 12 = 1) : v.Complete charts j r C H := by
  intro _ x inj first run
  exfalso
  have inside (n : ℕ) : DNF.Holds C (x n).val := by
    induction n with
    | zero => exact first
    | succ n ih => exact g.into _ _ ih (run n)
  let y := fun n => (⟨x n, inside n⟩ : Points C)
  have shifted (n : ℕ) : Function.Injective (fun m => y (m+n)) :=
    fun _ _ h => Nat.add_right_cancel (inj (congrArg Subtype.val h))
  have powers (n : ℕ) (t : F) : ∀ᶠ m in cofinite,
      E.value t (y (m+n)) = E.value ((σ^n) t) (y m) := by
    induction n generalizing t with
    | zero => simp
    | succ n ih =>
      filter_upwards [ih (σ t), cofinite_comp (compat t) _ (shifted n)] with m hm hs
      rw [← Nat.add_assoc, pow_succ]
      exact (hs (y (m + n + 1)) (run _)).trans hm
  have repeatCoord (i : Fin d) :
      ∀ᶠ m in cofinite, (x (m+12)).val i = (x m).val i := by
    filter_upwards [powers 12 (a i), cofinite_comp (coords i) _ (shifted 12),
      cofinite_comp (coords i) _ (shifted 0)] with m h h₁ h₂
    rw [hσ] at h
    exact h₁.trans (h.trans h₂.symm)
  have all : ∀ᶠ m in cofinite, ∀ i, (x (m+12)).val i = (x m).val i :=
    eventually_all.mpr repeatCoord
  obtain ⟨m,hm⟩ := all.exists
  have := inj (Subtype.ext (funext hm))
  omega

end Q476.CurveGenericValues
