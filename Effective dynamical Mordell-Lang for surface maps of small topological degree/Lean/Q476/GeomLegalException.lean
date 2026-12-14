import Mathlib
import Q476.GeomLegalGraph
import Q476.GeomDetection

/-!
# Q476. The exceptional set on the actual legal triple graph

On the legal domain the common zeros are relatively closed. Pulling the
ambient closure back to the domain therefore recovers exactly those zeros.
In particular, a nonzero chart evaluation witnesses properness on the surface.
-/

namespace Q476.GeomLegalException

open Algo GeomLegalGraph GeomKernelHeight
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)}
    {components : Fin s → DNF (Fin d) K}
    (g : ProjectiveLoci charts components) (k : ℕ)
    (P : GeomArithmeticBridge.Vector K d 2)

def bad : Set (NormalPoint K d) :=
  closure (Subtype.val '' {z : legal g k | vector P (ends g k z) (middle g k z) = 0})

theorem bad_closed : IsClosed (bad g k P) :=
  isClosed_closure

theorem bad_subset_surface (hs : IsClosed g.surface) : bad g k P ⊆ g.surface := by
  refine closure_minimal ?_ hs
  rintro _ ⟨z, _, rfl⟩
  exact z.property.1.1

/-- On the legal domain, the ambient closure adds no new zeros. -/
theorem mem_bad_iff {m b : ℕ}
    (hp : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b, 1])
    (z : legal g k) :
    z.val ∈ bad g k P ↔ vector P (ends g k z) (middle g k z) = 0 := by
  have closed : IsClosed {u : legal g k | vector P (ends g k u) (middle g k u) = 0} := by
    refine GeomDetection.vector_zero_closed (ends g k) (middle g k) P ?_
    intro j
    exact closed_equation g k (P j) (GeomGraded.hasDegrees_scaled_iff.mpr (hp j))
  unfold bad
  rw [← closure_subtype, closed.closure_eq] <;> rfl

theorem exceptional_proper {m b : ℕ}
    (hp : ∀ j, GeomLocal.HasDegrees (D := fun _ : Fin 2 => Fin d) (P j) m ![b, 1])
    (j₀ : Fin d)
    (hn : ∃ z : legal g k, vector P (ends g k z) (middle g k z) j₀ ≠ 0)
    (target : Set (NormalPoint K d)) (hs : IsClosed g.surface)
    (hirr : IsPreirreducible g.surface) (ht : IsClosed target)
    (pt : ¬ g.surface ⊆ target) :
    bad g k P ⊆ g.surface ∧ IsClosed (target ∪ bad g k P) ∧
      ¬ g.surface ⊆ target ∪ bad g k P := by
  have hb := bad_closed g k P
  refine ⟨bad_subset_surface g k P hs, ht.union hb, ?_⟩
  intro hall
  have hbad := (isPreirreducible_iff_isClosed_union_isClosed.mp hirr
    target (bad g k P) ht hb hall).resolve_left pt
  obtain ⟨z, hz⟩ := hn
  exact hz (congrFun ((mem_bad_iff g k P hp z).mp (hbad z.property.1.1)) j₀)

/-- An actual legal triple starting outside the exceptional closure
provides exactly the detection required by the arithmetic bridge. -/
theorem detects {F : Type*} [Field F] (φ : F →+* K) (m b : ℕ)
    (p q r : NormalPoint F d) (z : legal g k)
    (hx : ends g k z = ![φ ∘ p.val, φ ∘ r.val])
    (hy : middle g k z = φ ∘ q.val)
    (off : z.val ∉ bad g k P)
    (cross : ∀ i j, vector P (ends g k z) (middle g k z) i *
      middle g k z j ^ (m * (4*b+2+1)) =
        vector P (ends g k z) (middle g k z) j * middle g k z i ^ (m * (4*b+2+1))) :
    GeomArithmeticBridge.Detects φ (fun _ : Unit => P) (m * (4*b+2+1))
      ![p.val, r.val] q.val :=
  GeomDetection.detects_off_chart φ P m b p q r (ends g k) (middle g k)
    Subtype.val z hx hy off cross

end Q476.GeomLegalException
