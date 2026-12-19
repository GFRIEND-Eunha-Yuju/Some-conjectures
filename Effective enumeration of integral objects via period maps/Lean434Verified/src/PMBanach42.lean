import PMFrame42
import PMPiCompact42

/-! # Banach spaces on all ordered double intersections and their compact restriction -/
noncomputable section
open Filter Function Set Topology TopologicalSpace
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open HolRing Positive.CartanPerturbation
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Positive.Nested42.Atlas
variable {X : Type} [TopologicalSpace X] [Plots X] {M : ModSh.{0,0,0} (HolSheaf X)}
  (A : Atlas M)

abbrev face (n : ℕ) (i j : Fin A.size) := A.U n i ⊓ A.U n j
abbrev C0 (n : ℕ) := ∀ i : Fin A.size, (A.patch i).J → BH (A.U n i)
abbrev C1 (n : ℕ) := ∀ i j : Fin A.size, (A.patch i).J → BH (A.face n i j)

lemma face_le {m n : ℕ} (h : m ≤ n) (i j : Fin A.size) : A.face m i j ≤ A.face n i j :=
  inf_le_inf (A.mono h i) (A.mono h j)

/-- Restriction in frames attached to the first index, which are fixed across levels. -/
def restrict {m n : ℕ} (h : m ≤ n) : A.C1 n →L[ℂ] A.C1 m :=
  ContinuousLinearMap.piMap fun i => ContinuousLinearMap.piMap fun j =>
    ContinuousLinearMap.piMap fun _ => BH.pull (holInclusion (A.face_le h i j))

variable [CManifold X] [CompactSpace X]

theorem compact_restrict {m n : ℕ} (h : m < n) : IsCompactOperator (A.restrict h.le) := by
  apply compact_piMap
  intro i
  apply compact_piMap
  intro j
  apply compact_piMap
  intro k
  exact A.compactPairRestriction h i j

example (n : ℕ) : CompleteSpace (A.C0 n) := inferInstance
example (n : ℕ) : CompleteSpace (A.C1 n) := inferInstance
end Positive.Nested42.Atlas
