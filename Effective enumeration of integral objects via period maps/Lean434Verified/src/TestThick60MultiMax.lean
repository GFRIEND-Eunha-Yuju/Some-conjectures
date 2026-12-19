import TestThick60MultiClosed

/-! # A deepest closed stratum detecting the original class

`seed` specifies the labels that must remain. In particular take `{k}` to
keep the chosen starting prime, or `∅` to maximize over the entire family.
Neither the ambient divisor nor its cohomology class is changed. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X Y Z : Scheme.{0}} {ι : Type} {π : X ⟶ Sp ℂ} {B : ι → X.IdealSheafData}
    {N : ModSh.{0,0,0} X.𝒪} {q : ℤ} {c : N.H q} {s seed : Set ι}

/-- A maximum by cardinality, not merely an inclusion-maximal element. -/
structure MaxRestriction (B : ι → X.IdealSheafData) (N : ModSh.{0,0,0} X.𝒪)
    (q : ℤ) (c : N.H q) (seed s : Set ι) : Prop where
  contains : seed ⊆ s
  detected : ((multiInclusion B s).map𝒪.unitMod N).H q c ≠ 0
  bound : ∀ t : Set ι, seed ⊆ t → ((multiInclusion B t).map𝒪.unitMod N).H q c ≠ 0 →
    t.ncard ≤ s.ncard

theorem max_restriction (snc : π.SNC B) (seed : Set ι) (u : Y ⟶ X)
    (hu : multiIdeal B seed ≤ u.ker) (q : ℤ) (c : N.H q)
    (hc : (u.map𝒪.unitMod N).H q c ≠ 0) : ∃ s, MaxRestriction B N q c seed s := by
  classical
  have := snc.finite
  let := Fintype.ofFinite ι
  let good (t : Set ι) := seed ⊆ t ∧ ((multiInclusion B t).map𝒪.unitMod N).H q c ≠ 0
  let A := Finset.univ.filter good
  have mem (t : Set ι) : t ∈ A ↔ good t := by simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
  have yes : seed ∈ A := (mem seed).mpr ⟨Subset.rfl,unit_nonzero_of_ker_le _ u
    (by rw [multiInclusion,ker_subschemeι]; exact hu) hc⟩
  obtain ⟨s,hs,hmax⟩ := A.exists_max_image Set.ncard ⟨seed,yes⟩
  obtain ⟨le,h⟩ := (mem s).mp hs
  exact ⟨s,le,h,fun t ht hn ↦ hmax t ((mem t).mpr ⟨ht,hn⟩)⟩

namespace MaxRestriction
variable (h : MaxRestriction B N q c seed s)
include h

/-- The bound works for every model, including any smaller scheme mapping
into the prescribed closed intersection. -/
theorem bound_of_ker (t : Set ι) (ht : seed ⊆ t) (u : Y ⟶ X)
    (hu : multiIdeal B t ≤ u.ker) (hc : (u.map𝒪.unitMod N).H q c ≠ 0) :
    t.ncard ≤ s.ncard :=
  h.bound t ht (unit_nonzero_of_ker_le _ u (by rw [multiInclusion,ker_subschemeι]; exact hu) hc)

theorem vanishes [Finite ι] (t : Set ι) (ht : s ⊂ t) (u : Y ⟶ X)
    (hu : multiIdeal B t ≤ u.ker) : (u.map𝒪.unitMod N).H q c = 0 := by
  by_contra hz
  exact (Set.ncard_lt_ncard ht).not_ge (h.bound_of_ker t (h.contains.trans ht.1) u hu hz)

/-- Consecutive restriction vanishes for *any* closed model of the next cut. -/
theorem zero_next [Finite ι] (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal B s) (l : ι) (hl : l ∉ s)
    (j : Z ⟶ Y) (hj : j.ker = (B l).comap i) :
    (j.map𝒪.unitMod (i.map𝒪.pullMod N)).H q ((i.map𝒪.unitMod N).H q c) = 0 := by
  have hz := h.vanishes (insert l s) (Set.ssubset_insert hl) (j ≫ i)
    (ker_insert_label s i hi l j hj).ge
  exact not_ne_iff.mp (fun hn ↦ (unit_comp_nonzero_iff i j N q c).mpr hn hz)

/-- Separate same-degree lifts for each remaining label. The order of
quantifiers is essential: no claim is made about a common lift. -/
theorem lift_one (snc : π.SNC B) (i : Y ⟶ X) [IsClosedImmersion i]
    (hi : i.ker = multiIdeal B s) (l : ι) (hl : l ∉ s)
    {P : ModSh.{0,0,0} X.𝒪} {u : P.Hom N} (hu : LabelMap (B l) u) :
    ∃ b : (i.map𝒪.pullMod P).H q, b ≠ 0 ∧ (i.map𝒪.pullHom u).H q b = (i.map𝒪.unitMod N).H q c := by
  have := snc.finite
  let j := ((B l).comap i).subschemeι
  have hj : j.ker = (B l).comap i := ker_subschemeι _
  have hn := unit_nonzero_of_ker_le i (multiInclusion B s)
    (by rw [hi,multiInclusion,ker_subschemeι]) h.detected
  exact (snc_stratum_step snc s i hi l hl hu j hj q _ hn).2.resolve_right
    (not_not.mpr (h.zero_next i hi l hl j hj))
end MaxRestriction

#print axioms max_restriction
#print axioms MaxRestriction.bound_of_ker
#print axioms MaxRestriction.vanishes
#print axioms MaxRestriction.zero_next
#print axioms MaxRestriction.lift_one
end Q478.Power60
