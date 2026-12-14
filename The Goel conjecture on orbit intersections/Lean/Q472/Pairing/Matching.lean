import Q472.Pairing.Encoding
import Q472.Pairing.Minimal
import Q472.Pairing.Colors
import Q472.Pairing.Bijection

/-!
The finite pairing argument in §3. The height estimate supplies separation on
each minimal zero block after encoding. The Jordan coordinate maps separate
terms within each orbit. Neither input requires a preselected matching.
-/

namespace Q472.Pairing.Matching

variable {I J V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- A coordinate detecting only the specified term certifies both hypotheses
on the terms from one side of the equation. -/
theorem nonzero_injective_of_coordinates (L : I → V)
    (detect : ∀ i, ∃ p : V →+ W, p (L i) ≠ 0 ∧ ∀ k, k ≠ i → p (L k) = 0) :
    (∀ i, L i ≠ 0) ∧ Function.Injective L := by
  constructor
  · intro i h
    obtain ⟨p, hp, _⟩ := detect i
    exact hp (by rw [h, map_zero])
  · intro i k h
    obtain ⟨p, hp, hk⟩ := detect i
    by_contra hne
    exact hp ((congrArg p h).trans (hk k (Ne.symm hne)))

/-- Terms after moving the right side to the left. -/
def signed (L : I → V) (R : J → V) : I ⊕ J → V :=
  Sum.elim L (fun j => -R j)

/-- The only use of the height bound in the finite argument. -/
def SeparatedBlocks (f : I ⊕ J → W) : Prop :=
  ∀ b : Finset (I ⊕ J), b.Nonempty → (∑ z ∈ b, f z) = 0 →
    (∀ t : Finset (I ⊕ J), t ⊆ b → t.Nonempty → (∑ z ∈ t, f z) = 0 → t = b) →
    (∀ i k : I, Sum.inl i ∈ b → Sum.inl k ∈ b → i = k) ∧
    (∀ j k : J, Sum.inr j ∈ b → Sum.inr k ∈ b → j = k)

variable [Fintype I] [Fintype J]

/-- Every summand lies in a pair. This statement keeps both occurrence
indices, even before using within-side injectivity. -/
theorem cover_by_pairs (L : I → V) (R : J → V)
    (φ : V →+ W) (hφ : Function.Injective φ)
    (hl : ∀ i, L i ≠ 0) (hr : ∀ j, R j ≠ 0)
    (sep : SeparatedBlocks (fun z => φ (signed L R z)))
    (hsum : (∑ i, L i) = ∑ j, R j) (a : I ⊕ J) :
    ∃ i j, (a = Sum.inl i ∨ a = Sum.inr j) ∧ L i = R j := by
  classical
  have hz : (∑ z, φ (signed L R z)) = 0 := by
    apply (Encoding.sum_zero_iff φ hφ (signed L R) Finset.univ).mpr
    rw [Fintype.sum_sum_type]
    change (∑ i, L i) + (∑ j, -R j) = 0
    rw [Finset.sum_neg_distrib, hsum, add_neg_cancel]
  obtain ⟨b, _, ha, hb, hmin⟩ :=
    Minimal.exists_block (fun z => φ (signed L R z)) Finset.univ hz a (Finset.mem_univ a)
  obtain ⟨hlb, hrb⟩ := sep b ⟨a, ha⟩ hb hmin
  have hn : ∀ z ∈ b, signed L R z ≠ 0 := by
    intro z _
    cases z with
    | inl i => exact hl i
    | inr j => exact neg_ne_zero.mpr (hr j)
  obtain ⟨i, j, hij, he⟩ := Colors.block_pair (signed L R) b ⟨a, ha⟩
    ((Encoding.sum_zero_iff φ hφ (signed L R) b).mp hb) hn hlb hrb
  refine ⟨i, j, hij a ha, sub_eq_zero.mp ?_⟩
  rw [sub_eq_add_neg]
  exact he

/-- Outside the effective exceptional region, the two orbit sums agree
exactly when a bijection of active roots identifies all vector terms. -/
theorem sum_eq_iff_matching (L : I → V) (R : J → V)
    (φ : V →+ W) (hφ : Function.Injective φ)
    (hl : ∀ i, L i ≠ 0) (hr : ∀ j, R j ≠ 0)
    (hil : Function.Injective L) (hir : Function.Injective R)
    (sep : SeparatedBlocks (fun z => φ (signed L R z))) :
    (∑ i, L i) = (∑ j, R j) ↔ ∃ e : I ≃ J, ∀ i, L i = R (e i) := by
  constructor
  · intro h
    have cover := cover_by_pairs L R φ hφ hl hr sep h
    apply Bijection.exists_equiv L R hil hir
    · intro i
      obtain ⟨k, j, hk | hk, he⟩ := cover (.inl i)
      · exact ⟨j, (congrArg L (Sum.inl.inj hk)).trans he⟩
      · cases hk
    · intro j
      obtain ⟨i, k, hk | hk, he⟩ := cover (.inr j)
      · cases hk
      · exact ⟨i, he.trans (congrArg R (Sum.inr.inj hk).symm)⟩
  · rintro ⟨e, he⟩
    calc
      (∑ i, L i) = ∑ i, R (e i) := Finset.sum_congr rfl (fun i _ => he i)
      _ = ∑ j, R j := e.sum_comp R

end Q472.Pairing.Matching
