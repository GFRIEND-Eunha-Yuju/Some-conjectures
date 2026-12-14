import Q472.Univariate.EffectiveSeries
import Q472.Univariate.EffectiveCoeff
import Q472.Univariate.EffectiveValues
import Q472.Univariate.Samples

/-!
Uniform input for the estimates on every coordinate and residue class.
The computation enumerates list positions so that repeated bases retain
all their contributions to the grouped polynomial.
-/

namespace Q472.Univariate.EffectiveCatalog

open EffectiveSeries (xs bases)

variable {J K : Type*} [Field K] (coords : List J) (data : J → List (Kˣ × List K))

def degree : ℕ := (coords.map fun j => EffectiveSeries.degree (data j)).sum

def terms : ℕ := EffectiveValues.terms coords (fun j => bases (data j))

theorem degree_le {j : J} (hj : j ∈ coords) :
    EffectiveSeries.degree (data j) ≤ degree coords data := by
  induction coords with
  | nil => simp at hj
  | cons i coords ih =>
    have he : degree (i :: coords) data =
        EffectiveSeries.degree (data i) + degree coords data := by simp [degree]
    rw [he]
    rcases List.mem_cons.mp hj with rfl | hj
    · exact Nat.le_add_right _ _
    · exact (ih hj).trans (Nat.le_add_left _ _)

variable [DecidableEq K]

private def grouped (period b : ℕ) (j : J) (u : Kˣ) (k : ℕ) : K :=
  EffectiveCoeff.coeff (List.range (data j).length)
    (fun i => (((data j)[i]?).getD (1, [])).1) (EffectiveSeries.coeff (data j))
    (degree coords data) b period u k

def values (period : ℕ) : List K :=
  EffectiveValues.values (degree coords data) period coords (fun j => bases (data j))
    (grouped coords data period)

private theorem grouped_eq (period b : ℕ) {j : J} (hj : j ∈ coords)
    (u : Kˣ) (k : ℕ) :
    grouped coords data period b j u k = ((xs (data j)).poly b period u).coeff k := by
  refine EffectiveCoeff.coeff_eq (List.range (data j).length) (xs (data j)).a
    (EffectiveSeries.coeff (data j)) (degree coords data) b period u k
    (xs (data j)).s (xs (data j)).p ?_ ?_ ?_ ?_
  · apply List.nodup_range
  · intro i
    change i ∈ List.range (data j).length ↔ i ∈ Finset.range (data j).length
    rw [List.mem_range, Finset.mem_range]
  · intro i hi
    exact (EffectiveSeries.natDegree_le (data j) i hi).trans (degree_le coords data hj)
  · intro i _ l _
    exact EffectiveSeries.coeff_eq (data j) i l

private theorem powered_base (x : List (Kˣ × List K)) (b period : ℕ)
    {u : Kˣ} (hu : u ∈ (xs x).support b period) :
    ∃ a ∈ bases x, a ^ period = u := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp
    (Regroup.mem_image_of_mem (xs x).s (xs x).a (xs x).p b period hu)
  refine ⟨(xs x).a i, ?_, he⟩
  rw [EffectiveSeries.bases_eq]
  change i ∈ Finset.range x.length at hi
  exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Finset.mem_range.mp hi), rfl⟩

private theorem card_le (x : List (Kˣ × List K)) (b period : ℕ) :
    ((xs x).support b period).card ≤ (bases x).length := by
  unfold Search.Series.support Regroup.active
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  change (Finset.range x.length).card ≤ (bases x).length
  simp [EffectiveSeries.bases]

theorem cover (period : ℕ) {b : ℕ} (hb : b < period) {j : J} (hj : j ∈ coords) :
    ((xs (data j)).support b period).card ≤ terms coords data ∧
    (∀ u ∈ (xs (data j)).support b period, (u : K) ∈ values coords data period) ∧
    (∀ u ∈ (xs (data j)).support b period, ∀ v ∈ (xs (data j)).support b period,
      (↑(u / v) : K) ∈ values coords data period) ∧
    (∀ u ∈ (xs (data j)).support b period, ∀ k ≤ degree coords data,
      ((xs (data j)).poly b period u).coeff k ∈ values coords data period) ∧
    (∀ u ∈ (xs (data j)).support b period,
      ((xs (data j)).poly b period u).natDegree ≤ degree coords data) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (card_le (data j) b period).trans
      (EffectiveValues.length_le_terms coords (fun l => bases (data l)) hj)
  · intro u hu
    obtain ⟨a, ha, rfl⟩ := powered_base (data j) b period hu
    exact EffectiveValues.base_mem (degree coords data) period coords
      (fun l => bases (data l)) (grouped coords data period) hj ha
  · intro u hu v hv
    obtain ⟨a, ha, rfl⟩ := powered_base (data j) b period hu
    obtain ⟨z, hz, rfl⟩ := powered_base (data j) b period hv
    exact EffectiveValues.ratio_mem (degree coords data) period coords
      (fun l => bases (data l)) (grouped coords data period) hj ha hz
  · intro u hu k hk
    obtain ⟨a, ha, rfl⟩ := powered_base (data j) b period hu
    rw [← grouped_eq coords data period b hj]
    exact EffectiveValues.coeff_mem (degree coords data) period coords
      (fun l => bases (data l)) (grouped coords data period) hb hj ha hk
  · intro u _
    exact Samples.degree_le (xs (data j)).s (xs (data j)).a (xs (data j)).p
      b period (degree coords data)
      (fun i hi => (EffectiveSeries.natDegree_le (data j) i hi).trans
        (degree_le coords data hj)) u

end Q472.Univariate.EffectiveCatalog
