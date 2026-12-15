import CanonicalEncoded
import BoundEffective

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta
open OAI.NumberTheory.EffectiveVojta

namespace Q478.External

set_option synthInstance.maxSize 1000
set_option maxHeartbeats 2400000

/-- The same recursive solver works for every number field and all valid
single-chart presentations. Its output is interpreted on the specified chart. -/
theorem canonical_cut :
    ∃ g : Input →. Cut, Partrec g ∧
      ∀ (d : CanonicalDatum) (α : d.k) (c : CanonicalCode),
      d.valid α c → 0 < topologicalKrullDim d.X →
        ∃ e ∈ g (canonicalInput c), e.1 = 0 ∧
        IsClosed (d.problem.exception α d.chart e.2) ∧
        d.problem.exception α d.chart e.2 ≠ Set.univ ∧
        ∀ y : sp d.k ⟶ d.X, y ≫ d.π = 𝟙 _ →
          supp (spMap (algebraMap d.k (AlgebraicClosure d.k)) ≫ y) ∈
            d.problem.exception α d.chart e.2 := by
  obtain ⟨g, hg, h⟩ := rational_cut_computable
  refine ⟨g, hg, ?_⟩
  intro d α c hc hd
  obtain ⟨e, he, p, hp, hclosed, hproper, hall⟩ :=
    h (canonicalInput c) d.problem α (d.encoded α c hc) hd rfl
      (fun _ => rfl) d.empty
      ⟨unitContact d.emptySet d.embedding, rfl, one_mem_unitContact d.emptySet d.embedding⟩
  have unique {A : Type} (a p : A) (i : ℕ) (h : [a][i]? = some p) :
      i = 0 ∧ a = p := by
    cases i with
    | zero => exact ⟨rfl, Option.some.inj h⟩
    | succ i => simp at h
  have hi := unique d.chart p e.1 hp
  obtain ⟨hidx, hpatch⟩ := hi
  subst p
  exact ⟨e, he, hidx, hclosed, hproper, hall⟩

#print axioms canonical_cut

end Q478.External
