import Q474.Geometry.QuotientEuler
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Tactic.Abel

/-! A lattice separates the homogeneous pieces of a Laurent ideal if and only
if it separates them in each member of any given generating family. -/

namespace Q474.Geometry

open scoped Classical
open AddMonoidAlgebra
variable {K M ι : Type*} [Field K] [AddCommGroup M]

noncomputable def cosetPart (L : Submodule ℤ M) (a : M) (p : M →₀ K) : M →₀ K :=
  p.filter fun x => x - a ∈ L

theorem cosetPart_add (L : Submodule ℤ M) (a : M) (p q : M →₀ K) :
    cosetPart L a (p + q) = cosetPart L a p + cosetPart L a q :=
  Finsupp.filter_add

theorem cosetPart_mem_of_differences (V : Submodule K (M →₀ K))
    (L : Submodule ℤ M) (p : M →₀ K) (hp : p ∈ V)
    (hd : ∀ x ∈ p.support, ∀ y ∈ p.support, x - y ∈ L) (a : M) :
    cosetPart L a p ∈ V := by
  unfold cosetPart
  by_cases h : ∃ x ∈ p.support, x - a ∈ L
  · obtain ⟨x, hx, ha⟩ := h
    rw [(Finsupp.filter_eq_self_iff _ _).mpr ?_]
    · exact hp
    intro y hy
    simpa only [sub_add_sub_cancel] using L.add_mem
      (hd y (Finsupp.mem_support_iff.mpr hy) x hx) ha
  · rw [(Finsupp.filter_eq_zero_iff _ _).mpr ?_]
    · exact V.zero_mem
    intro x ha
    exact not_ne_iff.mp fun hx => h ⟨x, Finsupp.mem_support_iff.mpr hx, ha⟩

theorem minimal_differences_le_iff (V : Submodule K (M →₀ K)) (L : Submodule ℤ M) :
    supportDifferenceLattice (fun i : {p // MinimalSupport V p} => i.val.support) ≤ L ↔
      ∀ p ∈ V, ∀ a, cosetPart L a p ∈ V := by
  rw [supportDifferenceLattice_le_iff]
  constructor
  · intro h p hp
    refine minimalSupport_induction V (fun q => ∀ a, cosetPart L a q ∈ V)
      ?_ ?_ ?_ ?_ p hp
    · intro a
      rw [cosetPart, Finsupp.filter_zero]
      exact V.zero_mem
    · intro q hq
      exact cosetPart_mem_of_differences V L q hq.1 (h ⟨q, hq⟩)
    · intro q r hq hr a
      rw [cosetPart_add]
      exact V.add_mem (hq a) (hr a)
    · intro c q hq a
      have he : cosetPart L a (c • q) = c • cosetPart L a q := by
        ext x
        simp only [cosetPart, Finsupp.filter_apply, Finsupp.smul_apply]
        split <;> simp
      rw [he]
      exact V.smul_mem c (hq a)
  · intro h i x hx y hy
    by_contra hn
    have ht : (cosetPart L y i.val).support ⊂ i.val.support := by
      rw [cosetPart, Finsupp.support_filter]
      exact ⟨Finset.filter_subset _ _, fun hs => hn (Finset.mem_filter.mp (hs hx)).2⟩
    have he := i.property.2.2 _ (h i.val i.property.1 y) ht
    have hy' : y ∈ (cosetPart L y i.val).support := by
      rw [cosetPart, Finsupp.support_filter]
      exact Finset.mem_filter.mpr ⟨hy, by simp⟩
    simp [he] at hy'

theorem cosetPart_single_mul (L : Submodule ℤ M) (a t : M) (c : K)
    (p : AddMonoidAlgebra K M) :
    ofCoeff (cosetPart L a (single t c * p).coeff) =
      single t c * ofCoeff (cosetPart L (a - t) p.coeff) := by
  ext x
  simp only [coeff_ofCoeff, cosetPart, Finsupp.filter_apply, coeff_single_mul_apply,
    show -t + x - (a - t) = x - a by abel, mul_ite, mul_zero]

theorem cosetPart_mem_of_generators (V : Submodule K (M →₀ K))
    (P : ι → AddMonoidAlgebra K M)
    (hV : ∀ p : AddMonoidAlgebra K M, p.coeff ∈ V ↔ p ∈ Ideal.span (Set.range P))
    (L : Submodule ℤ M) (hP : ∀ i a, cosetPart L a (P i).coeff ∈ V) :
    ∀ p ∈ V, ∀ a, cosetPart L a p ∈ V := by
  have stable (p : AddMonoidAlgebra K M)
      (hp : p ∈ Submodule.span (AddMonoidAlgebra K M) (Set.range P)) :
      ∀ a, cosetPart L a p.coeff ∈ V := by
    induction hp using Submodule.span_induction with
    | mem p hp =>
      obtain ⟨i, rfl⟩ := hp
      exact hP i
    | zero =>
      intro a
      change cosetPart L a (0 : M →₀ K) ∈ V
      rw [cosetPart, Finsupp.filter_zero]
      exact V.zero_mem
    | add p q _ _ h k =>
      intro a
      rw [coeff_add, cosetPart_add]
      exact V.add_mem (h a) (k a)
    | smul u p _ h =>
      rw [smul_eq_mul]
      induction u using AddMonoidAlgebra.induction_linear with
      | zero =>
        intro a
        rw [zero_mul]
        change cosetPart L a (0 : M →₀ K) ∈ V
        rw [cosetPart, Finsupp.filter_zero]
        exact V.zero_mem
      | add u v hu hv =>
        intro a
        rw [add_mul, coeff_add, cosetPart_add]
        exact V.add_mem (hu a) (hv a)
      | single t c =>
        intro a
        apply (hV (ofCoeff (cosetPart L a (single t c * p).coeff))).mpr
        rw [cosetPart_single_mul]
        exact Ideal.mul_mem_left _ _ ((hV (ofCoeff (cosetPart L (a - t) p.coeff))).mp
          (h (a - t)))
  intro p hp
  exact stable (ofCoeff p) ((hV (ofCoeff p)).mp hp)

end Q474.Geometry
