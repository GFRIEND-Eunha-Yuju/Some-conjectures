import Q476.GeomLegalChart
import Q476.NormalNoetherian

/-!
# Q476. The closure of a legal inverse image

The target is pulled back on the iterated domain before taking the
ambient closure. Every maximal irreducible component of this closure
is the closure of its own legal points.
-/

namespace Q476.GeomInverseCover

open Algo TopologicalSpace
open scoped Q476.Algo.Zariski

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)}
    {components : Fin s → DNF (Fin d) K}
    (g : ProjectiveLoci charts components) (k : ℕ) (T : Set (NormalPoint K d))

def locus : Set (NormalPoint K d) :=
  iteratedDomain g.surface (atlasDomain charts) (definedValue charts) k ∩
    ((definedValue charts)^[k]) ⁻¹' T

theorem locus_subset_surface : locus g k T ⊆ g.surface := by
  obtain ⟨_, _, eq⟩ := iteratedDomain_open _ _ _
    ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩ g.maps g.continuous k
  intro x hx
  have h := hx.1
  rw [← eq] at h
  exact h.1

theorem closure_subset_surface (hs : IsClosed g.surface) :
    closure (locus g k T) ⊆ g.surface :=
  closure_minimal (locus_subset_surface g k T) hs

/-- At legal points, taking the closure has not introduced a new hit. -/
theorem locus_eq_closure_inter (ht : IsClosed T) :
    locus g k T = closure (locus g k T) ∩
      iteratedDomain g.surface (atlasDomain charts) (definedValue charts) k := by
  refine Set.Subset.antisymm (fun _ hx => ⟨subset_closure hx, hx.1⟩) ?_
  rintro x ⟨hc, hx⟩
  have cont := iteratedDomain_continuous _ _ _ g.continuous k
  have sub : locus g k T ⊆ iteratedDomain g.surface (atlasDomain charts)
      (definedValue charts) k := Set.inter_subset_left
  have him : (definedValue charts)^[k] x ∈ closure T :=
    ((cont x hx).mono sub).mem_closure hc (fun _ h => h.2)
  rw [ht.closure_eq] at him
  exact ⟨hx, him⟩

/-- Dominance by itself gives a legal point outside the closed inverse image. -/
theorem closure_proper
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (ht : IsClosed T) (miss : ¬ g.surface ⊆ T) :
    ¬ g.surface ⊆ closure (locus g k T) := by
  have meets : (g.surface ∩ Tᶜ).Nonempty := by
    by_contra h
    apply miss
    intro x hx
    by_contra hxt
    exact h ⟨x, hx, hxt⟩
  obtain ⟨V, _, ⟨x, hx, hv⟩, test⟩ :=
    GeomLegalChart.pullback (isOpen_atlasDomain _ g.homogeneous)
      g.maps g.continuous hdom ht.isOpen_compl meets k
  obtain ⟨hlegal, _, hout⟩ := (test x hx).mp hv
  intro cover
  have hit : x ∈ locus g k T := by
    rw [locus_eq_closure_inter g k T ht]
    exact ⟨cover hx, hlegal⟩
  exact hout hit.2

theorem proper_closed (hs : IsClosed g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (ht : IsClosed T) (miss : ¬ g.surface ⊆ T) :
    IsClosed (closure (locus g k T)) ∧ closure (locus g k T) ⊂ g.surface :=
  ⟨isClosed_closure, closure_subset_surface g k T hs, closure_proper g k T hdom ht miss⟩

/-- Each irreducible closed piece that meets the legal locus meets it densely. -/
theorem closure_inter_eq (hs : IsClosed g.surface) (ht : IsClosed T)
    (C : Set (NormalPoint K d)) (sub : C ⊆ closure (locus g k T))
    (closed : IsClosed C) (irr : IsPreirreducible C)
    (meets : (C ∩ locus g k T).Nonempty) :
    closure (C ∩ locus g k T) = C := by
  obtain ⟨V, hV, eq⟩ := iteratedDomain_open _ _ _
    ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩ g.maps g.continuous k
  have trace : C ∩ locus g k T = C ∩ V := by
    rw [locus_eq_closure_inter g k T ht, ← eq]
    exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2.2⟩,
      fun h => ⟨h.1, sub h.1, closure_subset_surface g k T hs (sub h.1), h.2⟩⟩
  rw [trace] at meets ⊢
  exact Set.Subset.antisymm (closure_minimal Set.inter_subset_left closed)
    (subset_closure_inter_of_isPreirreducible_of_isOpen irr hV meets)

/-- Discard redundant pieces disjoint from the legal locus. The remaining
union is closed and already contains every legal hit, so it covers the closure. -/
theorem finite_cover (hs : IsClosed g.surface) (ht : IsClosed T) :
    ∃ parts : Set (Set (NormalPoint K d)), parts.Finite ∧
      (∀ C ∈ parts, IsClosed C) ∧ (∀ C ∈ parts, IsIrreducible C) ∧
      closure (locus g k T) = ⋃₀ parts ∧
      ∀ C ∈ parts, (C ∩ locus g k T).Nonempty ∧ closure (C ∩ locus g k T) = C := by
  obtain ⟨pieces, finite, closed, irr, cover⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible
      (show IsClosed (closure (locus g k T)) from isClosed_closure)
  let parts := {C ∈ pieces | (C ∩ locus g k T).Nonempty}
  have fin : parts.Finite := finite.subset fun _ h => h.1
  have cl : ∀ C ∈ parts, IsClosed C := fun C h => closed C h.1
  have sub (C : Set (NormalPoint K d)) (hc : C ∈ parts) :
      C ⊆ closure (locus g k T) := by
    rw [cover]
    exact fun _ h => ⟨C, hc.1, h⟩
  refine ⟨parts, fin, cl, fun C h => irr C h.1, ?_, ?_⟩
  · apply Set.Subset.antisymm
    · refine closure_minimal ?_ (fin.isClosed_sUnion cl)
      intro x hx
      have h : x ∈ closure (locus g k T) := subset_closure hx
      rw [cover] at h
      obtain ⟨C, hc, hxC⟩ := h
      exact ⟨C, ⟨hc, x, hxC, hx⟩, hxC⟩
    · rintro _ ⟨C, hc, hx⟩
      exact sub C hc hx
  · intro C hc
    exact ⟨hc.2, closure_inter_eq g k T hs ht C (sub C hc)
      (cl C hc) (irr C hc.1).2 hc.2⟩

/-- The conclusion holds for any maximal irreducible component, independently
of the finite decomposition chosen above. -/
theorem component_dense (hs : IsClosed g.surface) (ht : IsClosed T)
    (C : Set (NormalPoint K d)) (sub : C ⊆ closure (locus g k T))
    (irr : IsIrreducible C)
    (maximal : ∀ D, C ⊆ D → D ⊆ closure (locus g k T) → IsIrreducible D → D ⊆ C) :
    (C ∩ locus g k T).Nonempty ∧ closure (C ∩ locus g k T) = C := by
  classical
  obtain ⟨parts, fin, cl, hi, cover, dense⟩ := finite_cover g k T hs ht
  have covered : C ⊆ ⋃₀ (↑fin.toFinset : Set (Set (NormalPoint K d))) := by
    intro x hx
    have h := sub hx
    rw [cover] at h
    obtain ⟨D, hD, hxD⟩ := h
    exact ⟨D, fin.mem_toFinset.mpr hD, hxD⟩
  obtain ⟨D, hD, hCD⟩ := isIrreducible_iff_sUnion_isClosed.mp irr fin.toFinset
    (fun D h => cl D (fin.mem_toFinset.mp h)) covered
  have hd := fin.mem_toFinset.mp hD
  have incl : D ⊆ closure (locus g k T) := by
    rw [cover]
    exact fun _ h => ⟨D, hd, h⟩
  have eq := Set.Subset.antisymm hCD (maximal D hCD incl (hi D hd))
  rw [eq]
  exact dense D hd

end Q476.GeomInverseCover
