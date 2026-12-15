import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Topology.Continuous

namespace Q478.Desc

variable (G : Type*) [Group G] {X : Type*} [MulAction G X]

/-- Inverse translates run through all conjugates as the group element varies. -/
def conjugateOpen (U : Set X) : Set X :=
  ⋃ g : G, (fun x : X => g • x) ⁻¹' U

theorem mem_conjugateOpen {U : Set X} {x : X} :
    x ∈ conjugateOpen G U ↔ ∃ g : G, g • x ∈ U :=
  Set.mem_iUnion

theorem subset_conjugateOpen (U : Set X) : U ⊆ conjugateOpen G U := by
  intro x hx
  exact (mem_conjugateOpen G).2 ⟨1, by simpa only [one_smul] using hx⟩

theorem conjugateOpen_nonempty {U : Set X} (h : U.Nonempty) :
    (conjugateOpen G U).Nonempty :=
  h.mono (subset_conjugateOpen G U)

theorem conjugateOpen_invariant (U : Set X) (g : G) (x : X) :
    g • x ∈ conjugateOpen G U ↔ x ∈ conjugateOpen G U := by
  rw [mem_conjugateOpen, mem_conjugateOpen]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k * g, by rw [mul_smul]; exact hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k * g⁻¹, by rw [← mul_smul, mul_assoc, inv_mul_cancel, mul_one]; exact hk⟩

theorem conjugateOpen_disjoint {U T : Set X}
    (hi : ∀ g : G, ∀ x ∈ T, g • x ∈ T) (hdis : Disjoint U T) :
    Disjoint (conjugateOpen G U) T := by
  apply Set.disjoint_left.mpr
  intro x hx ht
  obtain ⟨g, hg⟩ := (mem_conjugateOpen G).mp hx
  exact Set.disjoint_left.mp hdis hg (hi g x ht)

variable [TopologicalSpace X]

theorem conjugateOpen_isOpen (hc : ∀ g : G, Continuous (fun x : X => g • x))
    {U : Set X} (hu : IsOpen U) : IsOpen (conjugateOpen G U) :=
  isOpen_iUnion fun g : G => hu.preimage (hc g)

/-- Geometric point step of descent.tex. Algebraic descent of the closed
complement and computation of its defining ideal are separate steps. -/
theorem removeConjugateOpen (hc : ∀ g : G, Continuous (fun x : X => g • x))
    {D U T : Set X} (hd : IsClosed D) (hu : IsOpen U) (hne : (D ∩ U).Nonempty)
    (ht : T ⊆ D) (hi : ∀ g : G, ∀ x ∈ T, g • x ∈ T) (hdis : Disjoint U T) :
    IsClosed (D \ conjugateOpen G U) ∧ (D \ conjugateOpen G U) ⊂ D ∧
      T ⊆ D \ conjugateOpen G U := by
  refine ⟨hd.inter (conjugateOpen_isOpen G hc hu).isClosed_compl, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    exact hx.1
  · obtain ⟨x, hx, hxu⟩ := hne
    intro h
    exact (h hx).2 (subset_conjugateOpen G U hxu)
  · intro x hx
    exact ⟨ht hx, fun h => Set.disjoint_left.mp (conjugateOpen_disjoint G hi hdis) h hx⟩

end Q478.Desc
