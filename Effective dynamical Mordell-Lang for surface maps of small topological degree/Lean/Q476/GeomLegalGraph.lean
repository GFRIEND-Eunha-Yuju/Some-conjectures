import Mathlib
import Q476.GeomChartEquations
import Q476.GeomIteratedAtlas

/-! Multihomogeneous equations on the legal triple graph are closed
in the relative Zariski topology of the source. -/

namespace Q476.GeomLegalGraph

open Algo MvPolynomial
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)}
    {components : Fin s → DNF (Fin d) K}

def legal (g : ProjectiveLoci charts components) (k : ℕ) : Set (NormalPoint K d) :=
  g.surface ∩ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) k ∩
    iteratedDomain g.surface (atlasDomain charts) (definedValue charts) (2*k)

def ends (g : ProjectiveLoci charts components) (k : ℕ)
    (u : legal g k) : Fin 2 → Fin d → K :=
  ![u.val.val, ((definedValue charts)^[2*k] u.val).val]

def middle (g : ProjectiveLoci charts components) (k : ℕ)
    (u : legal g k) : Fin d → K :=
  ((definedValue charts)^[k] u.val).val

theorem closed_equation (g : ProjectiveLoci charts components) (k : ℕ)
    (p : MvPolynomial (Sigma (fun _ : Fin 2 => Fin d) ⊕ Fin d) K)
    {b : Fin 2 → ℕ} {m : ℕ}
    (hp : GeomGraded.HasDegrees (D := fun _ : Fin 2 => Fin d) p b m) :
    IsClosed {u : legal g k | eval
      (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d) (ends g k u) (middle g k u))
      p = 0} := by
  apply isOpen_compl_iff.mp
  rw [isOpen_iff_mem_nhds]
  intro u hu
  obtain ⟨U, hU, huU, _, m₁, F₁, h₁, rep₁⟩ :=
    GeomIteratedAtlas.local_representation g k u.val u.property.1.2
  obtain ⟨V, hV, huV, _, m₂, F₂, h₂, rep₂⟩ :=
    GeomIteratedAtlas.local_representation g (2*k) u.val u.property.2
  obtain ⟨Q, hQ, test⟩ := GeomChartEquations.triple_representatives_iff
    X F₁ F₂ (isHomogeneous_X K) h₁ h₂ p hp
  have eqn (z : legal g k) (hz : z.val ∈ U ∩ V) :
      eval (GeomLocal.coordinates (D := fun _ : Fin 2 => Fin d)
        (ends g k z) (middle g k z)) p = 0 ↔ eval z.val.val Q = 0 :=
    test z.val.val z.val.val (middle g k z) ((definedValue charts)^[2*k] z.val).val
      ⟨1, one_ne_zero, by simp⟩
      (rep₁ z.val ⟨hz.1, z.property.1.1⟩)
      (rep₂ z.val ⟨hz.2, z.property.1.1⟩)
  have hopen : IsOpen {z : legal g k | z.val ∈ U ∩ V ∧ eval z.val.val Q ≠ 0} :=
    ((hU.inter hV).inter (isOpen_homogeneous_ne hQ)).preimage continuous_subtype_val
  have hhere : eval u.val.val Q ≠ 0 :=
    fun h => hu ((eqn u ⟨huU, huV⟩).mpr h)
  have hmem : u.val ∈ U ∩ V ∧ eval u.val.val Q ≠ 0 := ⟨⟨huU, huV⟩, hhere⟩
  apply Filter.mem_of_superset (hopen.mem_nhds (show u ∈ {z : legal g k | z.val ∈ U ∩ V ∧ eval z.val.val Q ≠ 0} from hmem))
  intro z hz hzero
  exact hz.2 ((eqn z hz.1).mp hzero)

end Q476.GeomLegalGraph
