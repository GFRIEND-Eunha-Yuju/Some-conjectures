import Q476.GeomInverseCover

/-!
# Q476. A simultaneous source and target chart on an active curve

An infinite set of legal hits is dense in its curve. Relative closedness
of the hit condition therefore makes every legal point a hit. The source
and image coordinates are normalized independently, allowing a constant
image as well as a nonconstant one.
-/

namespace Q476.GeomActiveChart

open Algo GeomInverseCover
open scoped Q476.Algo.Zariski

variable {L : Type*} [Field L] {d s : ℕ}

private theorem least_index (S : Set (NormalPoint L d)) (hne : S.Nonempty) :
    ∃ j : Fin d, IsLeast {i : Fin d | ∃ x ∈ S, x.val i ≠ 0} j := by
  classical
  let indices := Finset.univ.filter (fun i : Fin d => ∃ x ∈ S, x.val i ≠ 0)
  have h : indices.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi, _⟩ := x.property
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, hi.trans_ne one_ne_zero⟩⟩
  refine ⟨indices.min' h, (Finset.mem_filter.mp (Finset.min'_mem indices h)).2, ?_⟩
  intro i hi
  exact Finset.min'_le indices i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)

private theorem coordinate_open (i : Fin d) :
    IsOpen {x : NormalPoint L d | x.val i ≠ 0} := by
  simpa only [MvPolynomial.eval_X] using
    (isOpen_homogeneous_ne (MvPolynomial.isHomogeneous_X L i))

theorem trace_dense (C : Set (NormalPoint L d)) (closed : IsClosed C)
    (irr : IsPreirreducible C) (U : Set (NormalPoint L d)) (hU : IsOpen U)
    (hne : (C ∩ U).Nonempty) : closure (C ∩ U) = C :=
  Set.Subset.antisymm (closure_minimal Set.inter_subset_left closed)
    (subset_closure_inter_of_isPreirreducible_of_isOpen irr hU hne)

/-- Any further nonempty open trace is dense on every intermediate domain
containing the trace and contained in the curve. -/
theorem trace_dense_on (C : Set (NormalPoint L d)) (irr : IsPreirreducible C)
    (U : Set (NormalPoint L d)) (hU : IsOpen U) (hne : (C ∩ U).Nonempty)
    (Z : Set (NormalPoint L d)) (inside : Z ⊆ C) (sub : C ∩ U ⊆ Z) :
    Dense ((Subtype.val : Z → NormalPoint L d) ⁻¹' U) := by
  have incl : C ∩ U ⊆ Subtype.val '' ((Subtype.val : Z → NormalPoint L d) ⁻¹' U) :=
    fun x hx => ⟨⟨x, sub hx⟩, hx.2, rfl⟩
  intro z
  rw [closure_subtype]
  exact closure_mono incl
    (subset_closure_inter_of_isPreirreducible_of_isOpen irr hU hne (inside z.property))

variable [DecidableEq L] {charts : List (Fin d → PolyExpr (Fin d) L)}
    {components : Fin s → DNF (Fin d) L}
    (g : ProjectiveLoci charts components) (N : ℕ) (T C : Set (NormalPoint L d))

theorem active_eq_domain (ht : IsClosed T) (closed : IsClosed C)
    (proper : ∀ U : Set (NormalPoint L d), U ⊆ C → IsClosed U → U ≠ C → U.Finite)
    (active : (C ∩ locus g N T).Infinite) :
    C ∩ locus g N T =
      C ∩ iteratedDomain g.surface (atlasDomain charts) (definedValue charts) N := by
  have he : C ∩ closure (locus g N T) = C := by
    by_contra hne
    have fin := proper _ Set.inter_subset_left (closed.inter isClosed_closure) hne
    exact active (fin.subset fun _ hx => ⟨hx.1, subset_closure hx.2⟩)
  rw [locus_eq_closure_inter g N T ht, ← Set.inter_assoc, he]

theorem active_open (ht : IsClosed T) (sub : C ⊆ g.surface) (closed : IsClosed C)
    (proper : ∀ U : Set (NormalPoint L d), U ⊆ C → IsClosed U → U ≠ C → U.Finite)
    (active : (C ∩ locus g N T).Infinite) :
    ∃ V : Set (NormalPoint L d), IsOpen V ∧ C ∩ locus g N T = C ∩ V := by
  obtain ⟨V, hV, he⟩ := iteratedDomain_open _ _ _
    ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩ g.maps g.continuous N
  refine ⟨V, hV, ?_⟩
  rw [active_eq_domain g N T C ht closed proper active, ← he]
  exact Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, sub h.1, h.2⟩⟩

theorem active_preirreducible (ht : IsClosed T) (sub : C ⊆ g.surface) (closed : IsClosed C)
    (irr : IsPreirreducible C)
    (proper : ∀ U : Set (NormalPoint L d), U ⊆ C → IsClosed U → U ≠ C → U.Finite)
    (active : (C ∩ locus g N T).Infinite) :
    IsPreirreducible (Set.univ : Set ↥(C ∩ locus g N T)) := by
  obtain ⟨V, hV, he⟩ := active_open g N T C ht sub closed proper active
  have h : IsPreirreducible (C ∩ locus g N T) := by
    rw [he]
    intro P Q hp hq hP hQ
    rw [Set.inter_assoc] at hP hQ
    obtain ⟨x, hx, ⟨hv, hxp⟩, _, hxq⟩ :=
      irr _ _ (hV.inter hp) (hV.inter hq) hP hQ
    exact ⟨x, ⟨hx, hv⟩, hxp, hxq⟩
  exact (Subtype.preirreducibleSpace h).isPreirreducible_univ

theorem exists_chart (ht : IsClosed T) (sub : C ⊆ g.surface) (closed : IsClosed C)
    (irr : IsPreirreducible C)
    (proper : ∀ U : Set (NormalPoint L d), U ⊆ C → IsClosed U → U ≠ C → U.Finite)
    (active : (C ∩ locus g N T).Infinite) :
    ∃ i j : Fin d, IsLeast {a : Fin d | ∃ x ∈ C, x.val a ≠ 0} i ∧
      ∃ U : Set (NormalPoint L d), IsOpen U ∧ (C ∩ U).Nonempty ∧
        C ∩ U ⊆ C ∩ locus g N T ∧
        ∀ x ∈ C ∩ U, x.val i = 1 ∧ (((definedValue charts)^[N]) x).val j = 1 := by
  let Z := C ∩ locus g N T
  let f := (definedValue charts)^[N]
  obtain ⟨V, hV, he⟩ := active_open g N T C ht sub closed proper active
  obtain ⟨p, hp⟩ := active.nonempty
  obtain ⟨i, hi⟩ := least_index C ⟨p, hp.1⟩
  obtain ⟨j, hj⟩ := least_index (f '' Z) ⟨f p, p, hp, rfl⟩
  have cont : ContinuousOn f Z :=
    (iteratedDomain_continuous _ _ _ g.continuous N).mono (fun _ hx => hx.2.1)
  obtain ⟨W, hW, pre⟩ := continuousOn_iff'.mp cont _ (coordinate_open (L := L) j)
  have test (x : NormalPoint L d) (hx : x ∈ Z) : (f x).val j ≠ 0 ↔ x ∈ W := by
    have h := Set.ext_iff.mp pre x
    simpa only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_setOf_eq, hx, and_true] using h
  have meet : (C ∩ (V ∩ W)).Nonempty := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hn⟩ := hj.1
    have hv : x ∈ C ∩ V := by rw [← he]; exact hx
    exact ⟨x, hv.1, hv.2, (test x hx).mp hn⟩
  let P := {x : NormalPoint L d | x.val i ≠ 0}
  have openP : IsOpen P := coordinate_open i
  have incl : C ∩ (P ∩ (V ∩ W)) ⊆ C ∩ locus g N T := by
    rw [he]
    exact fun _ hx => ⟨hx.1, hx.2.2.1⟩
  refine ⟨i, j, hi, P ∩ (V ∩ W), openP.inter (hV.inter hW),
    irr P _ openP (hV.inter hW) hi.1 meet, incl, ?_⟩
  intro x hx
  have hxZ : x ∈ Z := incl hx
  have hx' : f x ∈ f '' Z := ⟨x, hxZ, rfl⟩
  exact ⟨(GeomLegalChart.one_iff_ne_zero hi x hx.1).mpr hx.2.1,
    (GeomLegalChart.one_iff_ne_zero hj (f x) hx').mpr ((test x hxZ).mpr hx.2.2.2)⟩

end Q476.GeomActiveChart
