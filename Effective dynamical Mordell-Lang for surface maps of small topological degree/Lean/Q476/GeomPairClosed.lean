import Mathlib
import Q476.GeomChartPullback
import Q476.GeomChartScale
import Q476.GeomIteratedAtlas

/-!
# Q476. Closed equations on the graph of a legal iterate

On a neighborhood of each point, the second factor is represented by
one tuple of homogeneous forms. The first factor uses the identity tuple.
Only the second factor needs to be rescaled.
-/

namespace Q476.GeomPairClosed

open Algo MvPolynomial
open scoped Q476.Algo.Zariski

variable {L : Type*} [Field L] {d : ℕ}

theorem local_equation (F : Fin d → MvPolynomial (Fin d) L) {m : ℕ}
    (hF : ∀ a, (F a).IsHomogeneous m)
    (p : MvPolynomial (Sigma (fun _ : Fin 1 => Fin d) ⊕ Fin d) L) {i j : ℕ}
    (hp : GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) p ![i] j) :
    ∃ Q : MvPolynomial (Fin d) L, Q.IsHomogeneous (i + m * j) ∧
      ∀ x y : Fin d → L, (∃ t : L, t ≠ 0 ∧ y = t • (fun a => eval x (F a))) →
        (eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d) ![x] y) p = 0 ↔
          eval x Q = 0) := by
  obtain ⟨Q, hQ, heval⟩ := GeomChartPullback.blocks_substitute
    (D := fun _ : Fin 1 => Fin d) (fun _ => MvPolynomial.X) F
    (w := fun _ => 1) (fun _ => isHomogeneous_X L) hF p hp
  refine ⟨Q, ?_, ?_⟩
  · simpa [Fin.sum_univ_one] using hQ
  · rintro x y ⟨t, ht, rfl⟩
    have outer : (fun (_ : Fin 1) (a : Fin d) => eval x (MvPolynomial.X a)) = ![x] := by
      funext b a
      fin_cases b
      simp
    rw [heval x, outer]
    simpa only [one_smul] using GeomChartScale.eval_scale_eq_zero_iff
      (D := fun _ : Fin 1 => Fin d) p hp ![x] (fun a => eval x (F a))
      (fun _ => 1) t (fun _ => one_ne_zero) ht

variable [DecidableEq L] {s : ℕ} {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin s → DNF (Fin d) L} {T : Type*} [TopologicalSpace T]

/-- This supplies the closedness field of the inverse-graph component.
The parameter space need not itself be open in the surface. -/
theorem closed (g : ProjectiveLoci charts components) (k : ℕ)
    (ι : T → NormalPoint L d) (hι : Continuous ι)
    (h : ∀ u, ι u ∈ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) k)
    (r : MvPolynomial (Sigma (fun _ : Fin 1 => Fin d) ⊕ Fin d) L)
    (i j : ℕ) (hr : GeomGraded.HasDegrees (D := fun _ : Fin 1 => Fin d) r ![i] j) :
    IsClosed {u | eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d)
      ![(ι u).val] ((definedValue charts)^[k] (ι u)).val) r = 0} := by
  have surface (z : T) : ι z ∈ g.surface := by
    have hz := h z
    cases k with
    | zero => exact hz
    | succ n => exact hz.1.1
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨U, hU, huU, _, m, F, hF, rep⟩ :=
    GeomIteratedAtlas.local_representation g k (ι u) (h u)
  obtain ⟨Q, hQ, test⟩ := local_equation F hF r hr
  have equation (z : T) (hz : ι z ∈ U) :
      eval (GeomLocal.coordinates (D := fun _ : Fin 1 => Fin d)
        ![(ι z).val] ((definedValue charts)^[k] (ι z)).val) r = 0 ↔
          eval (ι z).val Q = 0 :=
    test (ι z).val _ (rep (ι z) ⟨hz, surface z⟩)
  have hopen : IsOpen {z : T | ι z ∈ U ∧ eval (ι z).val Q ≠ 0} :=
    (hU.inter (isOpen_homogeneous_ne hQ)).preimage hι
  have here : u ∈ {z : T | ι z ∈ U ∧ eval (ι z).val Q ≠ 0} :=
    ⟨huU, fun he => hu ((equation u huU).mpr he)⟩
  apply Filter.mem_of_superset (hopen.mem_nhds here)
  intro z hz hzero
  exact hz.2 ((equation z hz.1).mp hzero)

alias closed_equation := closed

end Q476.GeomPairClosed
