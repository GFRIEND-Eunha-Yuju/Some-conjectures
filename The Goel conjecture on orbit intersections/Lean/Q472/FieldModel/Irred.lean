import Q472.FieldModel.Monic
import Q472.FieldModel.Gauss
import Q472.FieldModel.Kronecker

/-!
Decide rational irreducibility of monic integer polynomials. The input
lists the coefficients in increasing order, omitting the final 1. For
each possible degree split we enumerate just the two complementary
lengths. All operations used by the test run on integers and lists.
-/

namespace Q472.FieldModel.Irred

private def words (B : ℕ) : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (List.range (2 * B + 1)).flatMap fun j : ℕ =>
      (words B n).map fun l => ((j : ℤ) - (B : ℤ)) :: l

private theorem mem_words (B : ℕ) (l : List ℤ)
    (h : ∀ i : ℕ, (l[i]?.getD 0).natAbs ≤ B) :
    l ∈ words B l.length := by
  induction l with
  | nil => simp [words]
  | cons x l ih =>
    have hx : x.natAbs ≤ B := by simpa using h 0
    have hl : l ∈ words B l.length := ih (fun i => by simpa using h (i + 1))
    rw [List.length_cons, words]
    have hi : (x + (B : ℤ)).toNat < 2 * B + 1 := by omega
    refine List.mem_flatMap.mpr ⟨(x + (B : ℤ)).toNat, List.mem_range.mpr hi, ?_⟩
    refine List.mem_map.mpr ⟨l, hl, ?_⟩
    have he : ((x + (B : ℤ)).toNat : ℤ) - (B : ℤ) = x := by omega
    exact congrArg (fun y : ℤ => y :: l) he

private def limit (p : List ℤ) : ℕ :=
  Kronecker.bound p.length
    (∑ i ∈ Finset.range (p.length + 1), ((p ++ [1])[i]?.getD 0).natAbs)

private theorem divisor_mem (p l : List ℤ)
    (hd : Lists.poly (l ++ [1]) ∣ Lists.poly (p ++ [1])) :
    l ∈ words (limit p) l.length := by
  apply mem_words
  intro i
  by_cases hi : i < l.length
  · have h := Kronecker.coeff_bound _ _ (Monic.monic p) hd i
    simp only [Monic.degree, Lists.coeff_poly, List.getElem?_append_left hi] at h
    exact h
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp

private def hasFactors (p : List ℤ) : Bool :=
  (List.range p.length).any fun i =>
    decide (0 < i) && ((words (limit p) i).any fun a =>
      (words (limit p) (p.length - i)).any fun b =>
        decide (0 < a.length) && (decide (0 < b.length) &&
          Lists.eqb (Lists.mul (a ++ [1]) (b ++ [1])) (p ++ [1])))

private theorem hasFactors_iff (p : List ℤ) :
    hasFactors p = true ↔
      ∃ a b : Polynomial ℤ, a.Monic ∧ b.Monic ∧
        0 < a.natDegree ∧ 0 < b.natDegree ∧ a * b = Lists.poly (p ++ [1]) := by
  simp only [hasFactors, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    Lists.eqb_iff, Lists.poly_mul]
  constructor
  · rintro ⟨_, _, _, a, _, b, _, ha, hb, hab⟩
    refine ⟨_, _, Monic.monic a, Monic.monic b, ?_, ?_, hab⟩
    · rwa [Monic.degree]
    · rwa [Monic.degree]
  · rintro ⟨a, b, ha, hb, hda, hdb, hab⟩
    obtain ⟨u, hu⟩ := Monic.exists_list a ha
    obtain ⟨v, hv⟩ := Monic.exists_list b hb
    subst a
    subst b
    have hd := Polynomial.natDegree_mul ha.ne_zero hb.ne_zero
    rw [hab, Monic.degree, Monic.degree, Monic.degree] at hd
    rw [Monic.degree] at hda hdb
    have hu' := divisor_mem p u ⟨_, hab.symm⟩
    have hv' := divisor_mem p v ⟨_, hab.symm.trans (mul_comm _ _)⟩
    refine ⟨u.length, List.mem_range.mpr (by omega), hda, u, hu', v, ?_, hda, hdb, hab⟩
    rw [show p.length - u.length = v.length by omega]
    exact hv'

/-- Reject constant inputs and search for a nontrivial monic factorization. -/
def check (p : List ℤ) : Bool :=
  decide (0 < p.length) && !(hasFactors p)

theorem check_iff (p : List ℤ) :
    check p = true ↔ 0 < p.length ∧
      Irreducible ((Lists.poly (p ++ [1])).map (Int.castRingHom ℚ)) := by
  by_cases hp : 0 < p.length
  · have hd : 0 < (Lists.poly (p ++ [1])).natDegree := by rwa [Monic.degree]
    rw [Gauss.irreducible_iff _ (Monic.monic p) hd, ← hasFactors_iff p]
    cases h : hasFactors p <;> simp [check, h, hp]
  · simp [check, hp]

end Q472.FieldModel.Irred
