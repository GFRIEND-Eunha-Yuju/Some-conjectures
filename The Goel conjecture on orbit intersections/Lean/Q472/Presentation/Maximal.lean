import Mathlib

/-!
Existence of the independent columns used in the presentation search.
The proof supplies a witness for termination of the search. It does not require
an effective test for membership in the divisible hull of a subgroup.
-/

namespace Q472.Presentation.Maximal

variable {G : Type*} [AddCommGroup G] {s r : ℕ}

private theorem coefficient_zero (g : (Fin r → ℤ) →+ G) (a : G)
    (h : ¬ ∃ n : ℕ, 0 < n ∧ ∃ y : Fin r → ℤ, n • a = g y)
    (z : ℤ) (y : Fin r → ℤ) (hz : z • a + g y = 0) : z = 0 := by
  have he : z • a = -g y := eq_neg_iff_add_eq_zero.mpr hz
  rcases lt_trichotomy z 0 with hn | heq | hp
  · exfalso
    refine h ⟨(-z).toNat, by omega, y, ?_⟩
    have hc : ((-z).toNat : ℤ) = -z := by omega
    rw [← natCast_zsmul, hc, neg_smul, he, neg_neg]
  · exact heq
  · exfalso
    refine h ⟨z.toNat, by omega, -y, ?_⟩
    have hc : (z.toNat : ℤ) = z := by omega
    rw [← natCast_zsmul, hc, he, map_neg]

private def extend (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (a : Fin s → ℤ) :
    (Fin (r + 1) → ℤ) →+ (Fin s → ℤ) where
  toFun x := x 0 • a + ι (fun i => x i.succ)
  map_zero' := by
    change (0 : ℤ) • a + ι 0 = 0
    simp
  map_add' x y := by
    change (x 0 + y 0) • a +
      ι ((fun i : Fin r => x i.succ) + (fun i : Fin r => y i.succ)) = _
    rw [add_smul, map_add]
    exact add_add_add_comm _ _ _ _

private theorem extend_cons (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (a : Fin s → ℤ)
    (k : ℤ) (y : Fin r → ℤ) : extend ι a (Fin.cons k y) = k • a + ι y := by
  simp [extend]

private theorem injective_extend (f : (Fin s → ℤ) →+ G)
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (a : Fin s → ℤ)
    (hi : Function.Injective (f.comp ι))
    (h : ¬ ∃ n : ℕ, 0 < n ∧ ∃ y : Fin r → ℤ, n • f a = f (ι y)) :
    Function.Injective (f.comp (extend ι a)) := by
  have hker (x : Fin (r + 1) → ℤ) (hx : f (extend ι a x) = 0) : x = 0 := by
    change f (x 0 • a + ι (fun i => x i.succ)) = 0 at hx
    rw [map_add, map_zsmul] at hx
    have hx0 := coefficient_zero (f.comp ι) (f a) h (x 0) (fun i => x i.succ) hx
    rw [hx0, zero_smul, zero_add] at hx
    have ht : (fun i : Fin r => x i.succ) = 0 :=
      hi (hx.trans (map_zero (f.comp ι)).symm)
    funext j
    cases j using Fin.cases with
    | zero => exact hx0
    | succ i => exact congrFun ht i
  intro x y hxy
  apply sub_eq_zero.mp
  apply hker
  rw [map_sub, map_sub]
  exact sub_eq_zero.mpr hxy

private theorem cover_finset (f : (Fin s → ℤ) →+ G) (t : Finset (Fin s)) :
    ∃ r : ℕ, ∃ ι : (Fin r → ℤ) →+ (Fin s → ℤ), Function.Injective (f.comp ι) ∧
      ∀ i ∈ t, ∃ n : ℕ, 0 < n ∧ ∃ y : Fin r → ℤ,
        n • f (Pi.single i (1 : ℤ)) = f (ι y) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ?_, ?_⟩
    · intro x y _
      funext i
      exact Fin.elim0 i
    · simp
  | @insert i t _hi ih =>
    obtain ⟨r, ι, hi, ht⟩ := ih
    by_cases h : ∃ n : ℕ, 0 < n ∧ ∃ y : Fin r → ℤ,
        n • f (Pi.single i (1 : ℤ)) = f (ι y)
    · refine ⟨r, ι, hi, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact h
      · exact ht j hj'
    · refine ⟨r + 1, extend ι (Pi.single i (1 : ℤ)), injective_extend f ι _ hi h, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · refine ⟨1, Nat.zero_lt_one, Fin.cons 1 (0 : Fin r → ℤ), ?_⟩
        rw [extend_cons, map_zero, add_zero, one_smul, one_smul]
      · obtain ⟨n, hn, y, hy⟩ := ht j hj'
        refine ⟨n, hn, Fin.cons 0 y, ?_⟩
        rw [extend_cons, zero_smul, zero_add]
        exact hy

/-- Every generator has a positive multiple in the image of one free family.
This includes torsion generators and the case of an empty family. -/
theorem exists_independent_cover (f : (Fin s → ℤ) →+ G) :
    ∃ r : ℕ, ∃ ι : (Fin r → ℤ) →+ (Fin s → ℤ), Function.Injective (f.comp ι) ∧
      ∀ i : Fin s, ∃ n : ℕ, 0 < n ∧ ∃ y : Fin r → ℤ,
        n • f (Pi.single i (1 : ℤ)) = f (ι y) := by
  obtain ⟨r, ι, hi, ht⟩ := cover_finset f Finset.univ
  exact ⟨r, ι, hi, fun i => ht i (Finset.mem_univ i)⟩

end Q472.Presentation.Maximal
