import Q474.Geometry.CosetProjection
import Mathlib.Data.Finset.Powerset

/-! Given the membership table for all restrictions of the generators to
subsets of their supports, the unsaturated difference lattice is already
determined by those restrictions minimal among nonempty accepted subsets. -/

namespace Q474.Geometry

variable {K M ι : Type*} [Field K] [AddCommGroup M] [DecidableEq M]

def minimalBlocks (s : Finset M) (accept : Finset M → Bool) : Finset (Finset M) :=
  s.powerset.filter fun t => t ≠ ∅ ∧ accept t = true ∧
    ∀ u ∈ t.powerset, u ≠ ∅ → accept u = true → u = t

theorem mem_minimalBlocks (s t : Finset M) (accept : Finset M → Bool) :
    t ∈ minimalBlocks s accept ↔ t ⊆ s ∧ t ≠ ∅ ∧ accept t = true ∧
      ∀ u ⊆ t, u ≠ ∅ → accept u = true → u = t := by
  simp only [minimalBlocks, Finset.mem_filter, Finset.mem_powerset]

def blockSupports (P : ι → AddMonoidAlgebra K M) (accept : ι → Finset M → Bool)
    (b : Σ i, ↥(minimalBlocks (P i).coeff.support (accept i))) : Finset M :=
  b.2.val

private theorem block_differences_le (V : Submodule K (M →₀ K))
    (p : M →₀ K) (accept : Finset M → Bool)
    (ht : ∀ s ⊆ p.support, accept s = true ↔ p.filter (· ∈ s) ∈ V)
    (L : Submodule ℤ M) (hL : ∀ q ∈ V, ∀ a, cosetPart L a q ∈ V)
    (s : Finset M) (hs : s ∈ minimalBlocks p.support accept)
    (x : M) (hx : x ∈ s) (y : M) (hy : y ∈ s) : x - y ∈ L := by
  classical
  obtain ⟨hsub, _, ha, hm⟩ := (mem_minimalBlocks _ _ _).mp hs
  let u := s.filter fun z => z - y ∈ L
  have hu : u ⊆ s := Finset.filter_subset _ _
  have hy' : y ∈ u := Finset.mem_filter.mpr ⟨hy, by simp⟩
  have he : p.filter (· ∈ u) = cosetPart L y (p.filter (· ∈ s)) := by
    ext z
    simp only [u, cosetPart, Finsupp.filter_apply, Finset.mem_filter]
    split_ifs <;> simp_all
  have ht' : accept u = true := by
    rw [ht _ (hu.trans hsub), he]
    exact hL _ ((ht _ hsub).mp ha) y
  have he' := hm u hu (Finset.nonempty_iff_ne_empty.mp ⟨y, hy'⟩) ht'
  have hx' : x ∈ u := he'.symm ▸ hx
  exact (Finset.mem_filter.mp hx').2

private theorem restriction_split (p : M →₀ K) (s t : Finset M) (h : t ⊆ s) :
    p.filter (· ∈ s) = p.filter (· ∈ t) + p.filter (· ∈ s \ t) := by
  ext x
  by_cases hx : x ∈ t
  · simp [Finsupp.filter_apply, hx, h hx]
  · simp [Finsupp.filter_apply, hx]

private theorem project_accepted (V : Submodule K (M →₀ K))
    (p : M →₀ K) (accept : Finset M → Bool)
    (ht : ∀ s ⊆ p.support, accept s = true ↔ p.filter (· ∈ s) ∈ V)
    (L : Submodule ℤ M)
    (hL : ∀ s ∈ minimalBlocks p.support accept, ∀ x ∈ s, ∀ y ∈ s, x - y ∈ L)
    (s : Finset M) (hs : s ⊆ p.support) (ha : accept s = true) (a : M) :
    cosetPart L a (p.filter (· ∈ s)) ∈ V := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hmem := (ht _ hs).mp ha
    by_cases h : ∃ t ⊆ s, t ≠ ∅ ∧ accept t = true ∧ t ≠ s
    · obtain ⟨t, ht', ht0, hta, hne⟩ := h
      have hts : t ⊂ s := ⟨ht', fun hst => hne (Finset.Subset.antisymm ht' hst)⟩
      have hds : s \ t ⊂ s := by
        refine ⟨Finset.sdiff_subset, fun hd => ?_⟩
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr ht0
        exact (Finset.mem_sdiff.mp (hd (ht' hx))).2 hx
      have htmem := (ht _ (ht'.trans hs)).mp hta
      have had : accept (s \ t) = true := by
        apply (ht _ (hds.1.trans hs)).mpr
        rw [restriction_split p s t ht'] at hmem
        simpa only [add_sub_cancel_left] using V.sub_mem hmem htmem
      rw [restriction_split p s t ht', cosetPart_add]
      exact V.add_mem (ih t hts (ht'.trans hs) hta) (ih _ hds (hds.1.trans hs) had)
    · apply cosetPart_mem_of_differences V L _ hmem _ a
      intro x hx y hy
      rw [Finsupp.support_filter] at hx hy
      have hxs := (Finset.mem_filter.mp hx).2
      have hys := (Finset.mem_filter.mp hy).2
      refine hL s ((mem_minimalBlocks _ _ _).mpr ⟨hs,
        Finset.nonempty_iff_ne_empty.mp ⟨x, hxs⟩, ha, ?_⟩) x hxs y hys
      exact fun t ht' hne hta => not_ne_iff.mp fun hts => h ⟨t, ht', hne, hta, hts⟩

theorem finite_differences (V : Submodule K (M →₀ K))
    (P : ι → AddMonoidAlgebra K M)
    (hV : ∀ p : AddMonoidAlgebra K M, p.coeff ∈ V ↔ p ∈ Ideal.span (Set.range P))
    (accept : ι → Finset M → Bool)
    (ht : ∀ i, ∀ s ⊆ (P i).coeff.support,
      accept i s = true ↔ (P i).coeff.filter (· ∈ s) ∈ V) :
    supportDifferenceLattice (fun i : {p // MinimalSupport V p} => i.val.support) =
      supportDifferenceLattice (blockSupports P accept) := by
  apply le_antisymm
  · apply (minimal_differences_le_iff V _).mpr
    apply cosetPart_mem_of_generators V P hV
    intro i a
    have he : (P i).coeff.filter (· ∈ (P i).coeff.support) = (P i).coeff :=
      (Finsupp.filter_eq_self_iff _ _).mpr fun _ h => Finsupp.mem_support_iff.mpr h
    have ha : accept i (P i).coeff.support = true := by
      rw [ht i _ (Finset.Subset.refl _), he, hV]
      exact Ideal.subset_span (Set.mem_range_self i)
    have hproj := project_accepted V (P i).coeff (accept i) (ht i)
      (supportDifferenceLattice (blockSupports P accept))
      (fun s hs _ hx _ hy => supportDifference_mem (blockSupports P accept)
        (i := ⟨i, ⟨s, hs⟩⟩) hx hy) _ (Finset.Subset.refl _) ha a
    rwa [he] at hproj
  · rw [supportDifferenceLattice_le_iff]
    rintro ⟨i, s, hs⟩
    exact block_differences_le V (P i).coeff (accept i) (ht i) _
      ((minimal_differences_le_iff V _).mp le_rfl) s hs

theorem finite_minimalDifferenceLattice (V : Submodule K (M →₀ K))
    (P : ι → AddMonoidAlgebra K M)
    (hV : ∀ p : AddMonoidAlgebra K M, p.coeff ∈ V ↔ p ∈ Ideal.span (Set.range P))
    (accept : ι → Finset M → Bool)
    (ht : ∀ i, ∀ s ⊆ (P i).coeff.support,
      accept i s = true ↔ (P i).coeff.filter (· ∈ s) ∈ V) :
    minimalDifferenceLattice V =
      characterSaturation (supportDifferenceLattice (blockSupports P accept)) :=
  congrArg characterSaturation (finite_differences V P hV accept ht)

end Q474.Geometry
