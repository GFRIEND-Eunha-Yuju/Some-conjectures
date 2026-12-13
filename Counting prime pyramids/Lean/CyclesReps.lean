import CyclesBase

namespace Q404
open Finset Function Equiv.Perm
open scoped Classical
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {σ : Equiv.Perm ι} {J k : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_related (σ : Equiv.Perm ι) (x : ι) (n : ℕ) :
    σ.SameCycle x (σ^[n] x) := by
  rw [← Equiv.Perm.coe_pow]
  exact SameCycle.rfl.pow_right

private theorem short_of_minimal (x : ι) (h : minimalPeriod σ x ≤ J) :
    ∃ w : ShortWalk ι J, Follows σ w ∧ ∀ z ∈ walkSupport w, σ.SameCycle x z := by
  have hp : 0 < minimalPeriod σ x := by
    have hh : IsPeriodicPt σ (orderOf σ) x := by
      change σ^[orderOf σ] x = x
      rw [← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
      rfl
    exact hh.minimalPeriod_pos (orderOf_pos σ)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  let w : ShortWalk ι J := ⟨⟨m, by omega⟩, fun i => σ^[i.val] x⟩
  refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    apply Fin.ext
    exact (iterate_eq_iterate_iff_of_lt_minimalPeriod
      (show i.val < minimalPeriod σ x from hm.symm ▸ i.isLt)
      (show j.val < minimalPeriod σ x from hm.symm ▸ j.isLt)).mp hij
  · intro i
    change σ (σ^[i.val] x) = σ^[i.val + 1] x
    rw [iterate_succ_apply']
  · change σ (σ^[m] x) = x
    have ht : σ^[m.succ] x = x := by rw [← hm, iterate_minimalPeriod]
    rwa [iterate_succ_apply'] at ht
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact iter_related σ x i.val

theorem exists_reps (hJ : 0 < J) (h : ¬ ShortPacked σ J k) :
    ∃ T : Finset ι, T.card ≤ k + Fintype.card ι / J ∧
      ∀ x, ∃ y ∈ T, σ.SameCycle x y := by
  classical
  let q : ι → Quotient (SameCycle.setoid σ) := Quotient.mk _
  let r : ι → ι := fun x => (q x).out
  let T := univ.image r
  have hq (x : ι) : q (r x) = q x := Quotient.out_eq _
  have uniq {x y : ι} (hx : x ∈ T) (hy : y ∈ T) (he : σ.SameCycle x y) : x = y := by
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, rfl⟩ := mem_image.mp hy
    have eq : q (r a) = q (r b) := Quotient.sound he
    rw [hq, hq] at eq
    exact congrArg Quotient.out eq
  refine ⟨T, ?_, fun x => ⟨r x, mem_image_of_mem _ (mem_univ x), Quotient.exact (hq x).symm⟩⟩
  let S := T.filter (fun x => minimalPeriod σ x ≤ J)
  let L := T.filter (fun x => ¬ minimalPeriod σ x ≤ J)
  have hs : S.card ≤ k := by
    by_contra! hk
    apply h
    have hex (x : S) := short_of_minimal (σ := σ) x.val (J := J) (mem_filter.mp x.property).2
    choose w hw hrel using hex
    have eq {x y : S} {z : ι} (hx : z ∈ walkSupport (w x)) (hy : z ∈ walkSupport (w y)) :
        x = y := by
      exact Subtype.ext (uniq (mem_filter.mp x.property).1 (mem_filter.mp y.property).1
        ((hrel x z hx).trans (hrel y z hy).symm))
    have inj : Injective w := by
      intro x y he
      have hz : (w x).2 0 ∈ walkSupport (w x) := mem_image_of_mem _ (mem_univ _)
      exact eq hz (by simpa only [← he] using hz)
    refine ⟨univ.image w, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ inj, card_univ, Fintype.card_coe]
      exact hk.le
    · intro a ha
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      exact hw x
    · intro a ha b hb hab
      obtain ⟨x, _, rfl⟩ := mem_image.mp ha
      obtain ⟨y, _, rfl⟩ := mem_image.mp hb
      exact disjoint_left.mpr fun _ hz hz' => hab (congrArg w (eq hz hz'))
  have hl : L.card ≤ Fintype.card ι / J := by
    let f : (↥L × Fin J) → ι := fun a => σ^[a.2.val] a.1.val
    have hf : Injective f := by
      rintro ⟨x,i⟩ ⟨y,j⟩ (he : σ^[i.val] x.val = σ^[j.val] y.val)
      have hx := iter_related σ x.val i.val
      rw [he] at hx
      have e : x = y := Subtype.ext (uniq (mem_filter.mp x.property).1
        (mem_filter.mp y.property).1 (hx.trans (iter_related σ y.val j.val).symm))
      subst y
      have hp : J < minimalPeriod σ x.val := lt_of_not_ge (mem_filter.mp x.property).2
      have eij : i = j := Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod
        (i.isLt.trans hp) (j.isLt.trans hp)).mp he)
      rw [eij]
    apply (Nat.le_div_iff_mul_le hJ).mpr
    simpa using Fintype.card_le_of_injective f hf
  have e : S.card + L.card = T.card := card_filter_add_card_filter_not (fun x => minimalPeriod σ x ≤ J)
  exact e ▸ Nat.add_le_add hs hl
end
end Q404

