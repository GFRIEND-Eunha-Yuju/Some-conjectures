import Q472.Expansion.Split
import Q472.Expansion.Orbit

/-!
Section 3. Discard a finite initial segment so that the remaining
primary components all have nonzero eigenvalue. An eventually zero
orbit is represented by an empty family.
-/

namespace Q472.Expansion.Tail

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem shift_commutes (A : Module.End ℂ V) (a : ℂ) (d k : ℕ) (x : V) :
    ((A - a • 1) ^ d) ((A ^ k) x) = (A ^ k) (((A - a • 1) ^ d) x) := by
  have hc : Commute (A - a • 1) A := by
    show (A - a • 1) * A = A * (A - a • 1)
    rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  rw [← Module.End.mul_apply, (hc.pow_pow d k).eq, Module.End.mul_apply]

/-- The last vector in a chain is an eigenvector, so shifting along
the orbit preserves the terminal exponent for each nonzero root. -/
theorem last_after_shift (A : Module.End ℂ V) {a : ℂ} (ha : a ≠ 0)
    (x : V) (d k : ℕ) (hlast : ((A - a • 1) ^ d) x ≠ 0)
    (hnext : ((A - a • 1) ^ (d + 1)) x = 0) :
    ((A - a • 1) ^ d) ((A ^ k) x) ≠ 0 := by
  have heig : A (((A - a • 1) ^ d) x) = a • (((A - a • 1) ^ d) x) := by
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply] at hnext
    exact sub_eq_zero.mp hnext
  rw [shift_commutes]
  induction k with
  | zero => simpa using hlast
  | succ k ih =>
    rw [pow_succ A k, Module.End.mul_apply, heig, map_smul]
    exact smul_ne_zero ha ih

/-- For each finite-dimensional orbit, the tail admits the expansion
data used in the matching theorem, without invertibility of the operator. -/
theorem exists_data [FiniteDimensional ℂ V] (A : Module.End ℂ V) (z : V) :
    ∃ k : ℕ, ∃ s : Finset ℂ, Nonempty (Orbit.Data A ((A ^ k) z) ↥s) := by
  classical
  obtain ⟨t, y, d, hsum, hd⟩ := Split.primary_decomposition A z
  refine ⟨d 0 + 1, t.erase 0, ⟨{
    a := fun i => i.val
    x := fun i => (A ^ (d 0 + 1)) (y i.val)
    d := fun i => d i.val
    distinct := fun _ _ h => Subtype.ext h
    nonzero := fun i => (Finset.mem_erase.mp i.property).1
    sum_eq := ?_
    last := ?_
    next := ?_
  }⟩⟩
  · rw [hsum, map_sum]
    calc
      (∑ a ∈ t, (A ^ (d 0 + 1)) (y a)) =
          ∑ a ∈ t.erase 0, (A ^ (d 0 + 1)) (y a) := by
        symm
        refine Finset.sum_subset (Finset.erase_subset 0 t) ?_
        intro a ha hnot
        have ha0 : a = 0 := by
          by_contra hne
          exact hnot (Finset.mem_erase.mpr ⟨hne, ha⟩)
        subst a
        simpa using (hd 0 ha).2.2
      _ = _ := (Finset.sum_attach (t.erase 0) (fun a => (A ^ (d 0 + 1)) (y a))).symm
  · intro i
    obtain ⟨hne, hi⟩ := Finset.mem_erase.mp i.property
    exact last_after_shift A hne (y i.val) (d i.val) (d 0 + 1)
      (hd i.val hi).2.1 (hd i.val hi).2.2
  · intro i
    have hi := (Finset.mem_erase.mp i.property).2
    rw [shift_commutes, (hd i.val hi).2.2, map_zero]

end Q472.Expansion.Tail
