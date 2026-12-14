import Q476.AlgoPeriodic
import Q476.AlgoFiniteVariables
import Q476.AlgoEmbedding
import Q476.AlgoDetect
import Q476.ZeroSearch

/-! Decide the periodic-curve branch over an enumerated algebraically
closed extension, while iterating the original points in the base field. -/

namespace Q476.Algo

variable {K L : Type*} [Field K] [DecidableEq K] [Field L] [DecidableEq L]
  [CharZero L] [Encodable L] [IsAlgClosed L] {d s : ℕ}

def polynomialDecision {σ : Type} [Fintype σ] [DecidableEq σ] (ps : List (PolyExpr σ L)) :
    Bool :=
  finiteZeroSystem (fun n qs => zeroSystem (K := L) (n := n) qs) ps

theorem polynomialDecision_iff {σ : Type} [Fintype σ] [DecidableEq σ]
    (ps : List (PolyExpr σ L)) :
    polynomialDecision ps = true ↔ ∃ x : σ → L, ∀ p ∈ ps, p.value x = 0 :=
  finiteZeroSystem_iff (fun n qs => zeroSystem (K := L) (n := n) qs)
    (fun n qs => zeroSystem_iff (n := n) qs) ps

def onComponent (F : DNF (Fin d) L) (p : NormalPoint L d) : Bool :=
  F.any fun c =>
    c.zeros.all (fun q => decide (q.value p.val = 0)) &&
      c.nonzeros.all (fun q => decide (q.value p.val ≠ 0))

theorem onComponent_iff (F : DNF (Fin d) L) (p : NormalPoint L d) :
    onComponent F p = true ↔ DNF.Holds F p.val := by
  simp [onComponent, DNF.Holds, Clause.Holds, List.any_eq_true, List.all_eq_true]

variable (φ : K →+* L) (charts : List (Fin d → PolyExpr (Fin d) K))
    (k : ℕ) (components : Fin s → DNF (Fin d) L)

def componentTests : BranchTests (NormalPoint K d) s where
  membership := fun c p => onComponent (components c) (mapNormal φ p)
  positivePeriodic := fun c j =>
    dominantReturn (@polynomialDecision L _ _ _ _ _)
      (charts.map (mapChart φ)) (k*j) (components c)

variable [TopologicalSpace (NormalPoint L d)] [T1Space (NormalPoint L d)]

/-- Only topology and the interpretation of the path domain enter this
record. No equivalence with a precomputed periodicity test is assumed. -/
structure ComponentLoci (φ : K →+* L) (charts : List (Fin d → PolyExpr (Fin d) K))
    (k : ℕ) (components : Fin s → DNF (Fin d) L) where
  domain : ℕ → Set (NormalPoint L d)
  iterate : ℕ → NormalPoint L d → NormalPoint L d
  closed : ∀ c, IsClosed {p : NormalPoint L d | DNF.Holds (components c) p.val}
  proper : ∀ c, ∀ S : Set (NormalPoint L d),
    S ⊆ {p | DNF.Holds (components c) p.val} → IsClosed S →
    S ≠ {p | DNF.Holds (components c) p.val} → S.Finite
  size : ∀ c, {p : NormalPoint L d | DNF.Holds (components c) p.val}.Subsingleton ∨
    {p : NormalPoint L d | DNF.Holds (components c) p.val}.Infinite
  surface : Set (NormalPoint L d)
  inside : ∀ c, ∀ p : NormalPoint L d, DNF.Holds (components c) p.val → p ∈ surface
  openDomain : ∀ j, 0 < j → ∃ V : Set (NormalPoint L d), IsOpen V ∧ surface ∩ V = domain j
  continuous : ∀ j, 0 < j → ContinuousOn (iterate j) (domain j)
  graph : ∀ j, 0 < j → ∀ p ∈ surface, ∀ q : NormalPoint L d,
    partialIterate (projectiveStep (charts.map (mapChart φ))) (k*j) p = some q ↔
      p ∈ domain j ∧ iterate j p = q

namespace ComponentLoci

variable {φ charts k components}
  (g : ComponentLoci (d := d) (s := s) φ charts k components)

theorem openRelative (c : Fin s) (j : ℕ) (hj : 0 < j) :
    ∃ V : Set (NormalPoint L d), IsOpen V ∧
      {p | DNF.Holds (components c) p.val} ∩ V =
      {p | DNF.Holds (components c) p.val} ∩ g.domain j := by
  obtain ⟨V, hV, eq⟩ := g.openDomain j hj
  refine ⟨V, hV, ?_⟩
  rw [← eq]
  exact Set.ext fun p => ⟨fun h => ⟨h.1, g.inside c p h.1, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

def geometry : BranchGeometry (componentTests φ charts k components) (NormalPoint L d) where
  embed := ⟨mapNormal φ, mapNormal_injective φ⟩
  component := fun c => {p | DNF.Holds (components c) p.val}
  domain := g.domain
  iterate := g.iterate
  closed := g.closed
  proper := g.proper
  continuous := g.continuous
  membership_iff := fun c p => onComponent_iff _ _
  periodic_iff := fun c j hj =>
    dominantReturn_geometric (@polynomialDecision L _ _ _ _ _)
      (@polynomialDecision_iff L _ _ _ _ _) (charts.map (mapChart φ)) (k*j) (components c)
      {p | DNF.Holds (components c) p.val} (g.domain j) (g.iterate j)
      (fun _ => Iff.rfl) (fun p hp => g.graph j hj p (g.inside c p hp))
      (g.closed c) (g.proper c) (g.size c) (g.openRelative c j hj) (g.continuous j hj)

theorem compatible (j : ℕ) (hj : 0 < j) (p q : NormalPoint K d)
    (hp : mapNormal φ p ∈ g.surface)
    (run : partialIterate (projectiveStep charts) (k*j) p = some q) :
    g.geometry.embed p ∈ g.geometry.domain j ∧
      g.geometry.iterate j (g.geometry.embed p) = g.geometry.embed q := by
  apply (g.graph j hj (mapNormal φ p) hp (mapNormal φ q)).mp
  rw [partialIterate_map, run]
  rfl

end ComponentLoci
end Q476.Algo
