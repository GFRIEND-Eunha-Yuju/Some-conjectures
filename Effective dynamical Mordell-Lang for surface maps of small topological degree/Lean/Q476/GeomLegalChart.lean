import Mathlib
import Q476.GeomLegalGraph

/-!
# A common affine chart for the legal triple graph

Choose the least coordinate that is nonzero somewhere on the surface.
Wherever that coordinate is nonzero, normalization makes it one.
Dominance pulls each nonempty open trace back to another nonempty
open trace, including the conditions that the iterate is defined.
-/

namespace Q476.GeomLegalChart

open Algo GeomLegalGraph
open scoped Q476.Algo.Zariski

private theorem maps_iterated {Y : Type*} {S D : Set Y} {f : Y → Y} (n : ℕ)
    (x : Y) (hx : x ∈ iteratedDomain S D f n) : f^[n] x ∈ S := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [iteratedDomain] at hx
    exact ih (f x) hx.2

theorem pullback {Y : Type*} [TopologicalSpace Y] {S D : Set Y} {f : Y → Y}
    (openD : IsOpen D) (maps : Set.MapsTo f (S ∩ D) S)
    (cont : ContinuousOn f (S ∩ D)) (dom : S ⊆ closure (f '' (S ∩ D)))
    {U : Set Y} (openU : IsOpen U) (meets : (S ∩ U).Nonempty) (n : ℕ) :
    ∃ V : Set Y, IsOpen V ∧ (S ∩ V).Nonempty ∧
      ∀ x ∈ S, (x ∈ V ↔ x ∈ iteratedDomain S D f n ∧ f^[n] x ∈ S ∧ f^[n] x ∈ U) := by
  induction n with
  | zero =>
    refine ⟨U, openU, meets, ?_⟩
    intro x hx
    simp only [iteratedDomain, Function.iterate_zero_apply, hx, true_and]
  | succ n ih =>
    obtain ⟨V, openV, ⟨p, hp, hpV⟩, test⟩ := ih
    obtain ⟨W, openW, hw⟩ := continuousOn_iff'.mp cont V openV
    have equiv (x : Y) (hx : x ∈ S ∩ D) : f x ∈ V ↔ x ∈ W := by
      constructor
      · intro h
        have hx' : x ∈ f ⁻¹' V ∩ (S ∩ D) := ⟨h, hx⟩
        rw [hw] at hx'
        exact hx'.1
      · intro h
        have hx' : x ∈ W ∩ (S ∩ D) := ⟨h, hx⟩
        rw [← hw] at hx'
        exact hx'.1
    refine ⟨D ∩ W, openD.inter openW, ?_, ?_⟩
    · obtain ⟨_, hy, x, hx, rfl⟩ := mem_closure_iff.mp (dom hp) V openV hpV
      exact ⟨x, hx.1, hx.2, (equiv x hx).mp hy⟩
    · intro x hx
      rw [iteratedDomain, Function.iterate_succ_apply]
      constructor
      · rintro ⟨hd, hw'⟩
        have h : x ∈ S ∩ D := ⟨hx, hd⟩
        obtain ⟨hn, hs, hu⟩ := (test _ (maps h)).mp ((equiv x h).mpr hw')
        exact ⟨⟨h, hn⟩, hs, hu⟩
      · rintro ⟨⟨h, hn⟩, hs, hu⟩
        exact ⟨h.2, (equiv x h).mp ((test _ (maps h)).mpr ⟨hn, hs, hu⟩)⟩

variable {K : Type*} [Field K] [DecidableEq K] {d s : ℕ}
    {charts : List (Fin d → PolyExpr (Fin d) K)}
    {components : Fin s → DNF (Fin d) K}

def chart (g : ProjectiveLoci charts components) (k : ℕ) (j : Fin d) : Set (legal g k) :=
  {z | (∀ i, ends g k z i j = 1) ∧ middle g k z j = 1}

theorem legal_preirreducible (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsPreirreducible g.surface) : IsPreirreducible (legal g k) := by
  have rel := iteratedDomain_open _ _ _ ⟨_, isOpen_atlasDomain _ g.homogeneous, rfl⟩
    g.maps g.continuous
  obtain ⟨U, hU, eqU⟩ := rel k
  obtain ⟨V, hV, eqV⟩ := rel (2*k)
  have he : legal g k = g.surface ∩ (U ∩ V) := by
    rw [legal, ← eqU, ← eqV]
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [he]
  intro P Q hp hq hP hQ
  rw [Set.inter_assoc] at hP hQ
  obtain ⟨x, hx, ⟨huv, hxp⟩, _, hxq⟩ := hirr _ _
    ((hU.inter hV).inter hp) ((hU.inter hV).inter hq) hP hQ
  exact ⟨x, ⟨hx, huv⟩, hxp, hxq⟩

private theorem least_coordinate (S : Set (NormalPoint K d)) (hne : S.Nonempty) :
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

theorem one_iff_ne_zero {S : Set (NormalPoint K d)} {j : Fin d}
    (hj : IsLeast {i : Fin d | ∃ x ∈ S, x.val i ≠ 0} j)
    (x : NormalPoint K d) (hx : x ∈ S) : x.val j = 1 ↔ x.val j ≠ 0 := by
  refine ⟨fun h => h.trans_ne one_ne_zero, ?_⟩
  intro hn
  obtain ⟨i, hi, before⟩ := x.property
  have hji : j ≤ i := hj.2 ⟨x, hx, hi.trans_ne one_ne_zero⟩
  have he := hji.eq_or_lt.resolve_right (fun h => hn (before j h))
  rw [he, hi]

theorem chart_of_least (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts)))
    (j : Fin d) (hj : IsLeast {i : Fin d | ∃ x ∈ g.surface, x.val i ≠ 0} j) :
    (chart g k j).Nonempty ∧ IsOpen (chart g k j) ∧ Dense (chart g k j) := by
  let U := {x : NormalPoint K d | x.val j ≠ 0}
  have hU : IsOpen U := by
    simpa only [U, MvPolynomial.eval_X] using
      (isOpen_homogeneous_ne (MvPolynomial.isHomogeneous_X K j))
  have hu : (g.surface ∩ U).Nonempty := hj.1
  have pulls := pullback (isOpen_atlasDomain _ g.homogeneous)
    g.maps g.continuous hdom hU hu
  obtain ⟨V, hV, hv, testV⟩ := pulls k
  obtain ⟨W, hW, hw, testW⟩ := pulls (2*k)
  have hmeet := hirr.2 U (V ∩ W) hU (hV.inter hW) hu (hirr.2 V W hV hW hv hw)
  have ne : (chart g k j).Nonempty := by
    obtain ⟨x, hx, hxU, hxV, hxW⟩ := hmeet
    obtain ⟨h₁, hs₁, hu₁⟩ := (testV x hx).mp hxV
    obtain ⟨h₂, hs₂, hu₂⟩ := (testW x hx).mp hxW
    refine ⟨⟨x, ⟨hx, h₁⟩, h₂⟩, ?_, (one_iff_ne_zero hj _ hs₁).mpr hu₁⟩
    intro i
    fin_cases i
    · exact (one_iff_ne_zero hj x hx).mpr hxU
    · exact (one_iff_ne_zero hj _ hs₂).mpr hu₂
  have eq : chart g k j =
      (Subtype.val : legal g k → NormalPoint K d) ⁻¹' (U ∩ (V ∩ W)) := by
    ext z
    have hs := z.property.1.1
    constructor
    · rintro ⟨he, hm⟩
      have hs₁ := maps_iterated k z.val z.property.1.2
      have hs₂ := maps_iterated (2*k) z.val z.property.2
      refine ⟨(one_iff_ne_zero hj _ hs).mp (he 0), (testV _ hs).mpr ?_, (testW _ hs).mpr ?_⟩
      · exact ⟨z.property.1.2, hs₁, (one_iff_ne_zero hj _ hs₁).mp hm⟩
      · exact ⟨z.property.2, hs₂, (one_iff_ne_zero hj _ hs₂).mp (he 1)⟩
    · rintro ⟨hu', hv', hw'⟩
      obtain ⟨_, hs₁, hu₁⟩ := (testV z.val hs).mp hv'
      obtain ⟨_, hs₂, hu₂⟩ := (testW z.val hs).mp hw'
      refine ⟨?_, (one_iff_ne_zero hj _ hs₁).mpr hu₁⟩
      intro i
      fin_cases i
      · exact (one_iff_ne_zero hj _ hs).mpr hu'
      · exact (one_iff_ne_zero hj _ hs₂).mpr hu₂
  have op : IsOpen (chart g k j) := by
    rw [eq]
    exact (hU.inter (hV.inter hW)).preimage continuous_subtype_val
  letI : PreirreducibleSpace (legal g k) :=
    Subtype.preirreducibleSpace (legal_preirreducible g k hirr.2)
  exact ⟨ne, op, op.dense ne⟩

theorem exists_min_chart (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts))) :
    ∃ j : Fin d, IsLeast {i : Fin d | ∃ x ∈ g.surface, x.val i ≠ 0} j ∧
      (chart g k j).Nonempty ∧ IsOpen (chart g k j) ∧ Dense (chart g k j) := by
  obtain ⟨j, hj⟩ := least_coordinate _ hirr.1
  exact ⟨j, hj, chart_of_least g k hirr hdom j hj⟩

theorem exists_chart (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts))) :
    ∃ j : Fin d, (chart g k j).Nonempty ∧ IsOpen (chart g k j) ∧ Dense (chart g k j) := by
  obtain ⟨j, _, h⟩ := exists_min_chart g k hirr hdom
  exact ⟨j, h⟩

theorem legal_irreducible (g : ProjectiveLoci charts components) (k : ℕ)
    (hirr : IsIrreducible g.surface)
    (hdom : g.surface ⊆ closure (definedValue charts '' (g.surface ∩ atlasDomain charts))) :
    IsIrreducible (legal g k) := by
  obtain ⟨_, ⟨z, _⟩, _⟩ := exists_chart g k hirr hdom
  exact ⟨⟨z.val, z.property⟩, legal_preirreducible g k hirr.2⟩

end Q476.GeomLegalChart
