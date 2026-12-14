import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
Minimal supports in an arbitrary subspace of finitely supported functions.
Every elimination below takes place inside a finite set of indices, even
when the subspace is infinite-dimensional.
-/

namespace Q474.Geometry

variable {K ι : Type*} [Field K]

/-- A nonzero vector in the subspace whose support is minimal for inclusion. -/
def MinimalSupport (I : Submodule K (ι →₀ K)) (p : ι →₀ K) : Prop :=
  p ∈ I ∧ p ≠ 0 ∧ ∀ q ∈ I, q.support ⊂ p.support → q = 0

/-- Elimination of one coefficient strictly reduces any common support
bound containing the pivot. -/
theorem support_sub_ratio_smul_ssubset (p q : ι →₀ K) (s : Finset ι)
    (hp : p.support ⊆ s) (hq : q.support ⊆ s) (i : ι) (hi : i ∈ q.support) :
    (p - (p i / q i) • q).support ⊂ s := by
  constructor
  · intro j hj
    by_contra h
    have hp0 : p j = 0 := not_ne_iff.mp fun h' => h (hp (Finsupp.mem_support_iff.mpr h'))
    have hq0 : q j = 0 := not_ne_iff.mp fun h' => h (hq (Finsupp.mem_support_iff.mpr h'))
    exact (Finsupp.mem_support_iff.mp hj) (by simp [hp0, hq0])
  · intro h
    apply Finsupp.mem_support_iff.mp (h (hq hi))
    rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (Finsupp.mem_support_iff.mp hi), sub_self]

/-- Vectors supported on a given minimal support form a line. The
proportionality factor can be read off at any chosen coordinate. -/
theorem MinimalSupport.eq_smul_of_support_subset
    {I : Submodule K (ι →₀ K)} {p : ι →₀ K} (hp : MinimalSupport I p)
    (q : ι →₀ K) (hq : q ∈ I) (hsub : q.support ⊆ p.support)
    (i : ι) (hi : i ∈ p.support) :
    q = (q i / p i) • p := by
  apply sub_eq_zero.mp
  exact hp.2.2 _ (I.sub_mem hq (I.smul_mem _ hp.1))
    (support_sub_ratio_smul_ssubset q p p.support hsub (fun _ h => h) i hi)

/-- Induct on the number of nonzero coefficients. If a support is not
minimal, both the smaller vector and the remainder have smaller support. -/
theorem minimalSupport_induction (I : Submodule K (ι →₀ K)) (P : (ι →₀ K) → Prop)
    (zero : P 0) (minimal : ∀ p, MinimalSupport I p → P p)
    (add : ∀ p q, P p → P q → P (p + q))
    (smul : ∀ (a : K) p, P p → P (a • p))
    (p : ι →₀ K) (hp : p ∈ I) : P p := by
  classical
  suffices ∀ n : ℕ, ∀ r : ι →₀ K, r ∈ I → r.support.card = n → P r from
    this _ p hp rfl
  intro n
  induction n using Nat.strongRecOn
  rename_i n ih
  intro r hr hcard
  by_cases hr0 : r = 0
  · exact hr0.symm ▸ zero
  by_cases h : ∃ q ∈ I, q.support ⊂ r.support ∧ q ≠ 0
  · obtain ⟨q, hq, hsub, hne⟩ := h
    have existsIndex : ∃ i, i ∈ q.support := by
      by_contra hempty
      apply hne
      apply Finsupp.ext
      intro i
      rw [Finsupp.zero_apply]
      exact not_ne_iff.mp fun hi => hempty ⟨i, Finsupp.mem_support_iff.mpr hi⟩
    obtain ⟨i, hi⟩ := existsIndex
    have descend (v : ι →₀ K) (hv : v ∈ I) (hs : v.support ⊂ r.support) : P v :=
      ih v.support.card (lt_of_lt_of_eq (Finset.card_lt_card hs) hcard) v hv rfl
    have rem := descend (r - (r i / q i) • q) (I.sub_mem hr (I.smul_mem _ hq))
      (support_sub_ratio_smul_ssubset r q r.support (fun _ h => h) hsub.1 i hi)
    simpa only [sub_add_cancel] using
      add _ _ rem (smul (r i / q i) q (descend q hq hsub))
  · exact minimal r ⟨hr, hr0, fun q hq hs =>
      not_ne_iff.mp fun hne => h ⟨q, hq, hs, hne⟩⟩

/-- Minimal-support vectors span the full subspace, with no hypothesis
on the dimension or the number of available coordinates. -/
theorem span_minimalSupport (I : Submodule K (ι →₀ K)) :
    Submodule.span K {p | MinimalSupport I p} = I := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    exact fun _ hp => hp.1
  · intro p hp
    let S := Submodule.span K {v | MinimalSupport I v}
    exact minimalSupport_induction I (fun v => v ∈ S) S.zero_mem
      (fun _ h => Submodule.subset_span h) (fun _ _ => S.add_mem)
      (fun a _ => S.smul_mem a) p hp

end Q474.Geometry
