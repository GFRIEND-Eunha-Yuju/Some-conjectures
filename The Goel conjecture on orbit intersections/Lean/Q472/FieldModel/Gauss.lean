import Mathlib

/-!
For a positive-degree monic polynomial defining a candidate number field,
Gauss's lemma reduces rational irreducibility to an integral factor test.
The second form accepts divisors of either sign, as returned by Kronecker
interpolation.
-/

namespace Q472.FieldModel.Gauss

theorem irreducible_iff (p : Polynomial ℤ) (hp : p.Monic) (hpos : 0 < p.natDegree) :
    Irreducible (p.map (Int.castRingHom ℚ)) ↔
      ¬ ∃ a b : Polynomial ℤ, a.Monic ∧ b.Monic ∧
        0 < a.natDegree ∧ 0 < b.natDegree ∧ a * b = p := by
  rw [← Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive,
    hp.irreducible_iff_natDegree]
  constructor
  · rintro ⟨_, h⟩ ⟨a, b, ha, hb, hda, hdb, hab⟩
    exact (h a b ha hb hab).elim hda.ne' hdb.ne'
  · intro h
    refine ⟨?_, ?_⟩
    · intro he
      rw [he, Polynomial.natDegree_one] at hpos
      exact (lt_irrefl 0) hpos
    · intro a b ha hb hab
      by_cases hda : a.natDegree = 0
      · exact Or.inl hda
      · refine Or.inr ?_
        by_contra hdb
        exact h ⟨a, b, ha, hb, Nat.pos_of_ne_zero hda, Nat.pos_of_ne_zero hdb, hab⟩

private theorem degree_zero_of_unit (q : Polynomial ℤ) (hq : IsUnit q) :
    q.natDegree = 0 := by
  obtain ⟨r, hr⟩ := hq.exists_right_inv
  have hd := Polynomial.natDegree_mul hq.ne_zero (right_ne_zero_of_mul_eq_one hr)
  rw [hr, Polynomial.natDegree_one] at hd
  omega

theorem irreducible_iff_no_proper_factor (p : Polynomial ℤ) (hp : p.Monic)
    (hpos : 0 < p.natDegree) :
    Irreducible (p.map (Int.castRingHom ℚ)) ↔
      ¬ ∃ q : Polynomial ℤ, q ∣ p ∧ 0 < q.natDegree ∧ q.natDegree < p.natDegree := by
  constructor
  · rintro hirr ⟨q, ⟨r, hqr⟩, hq, hlt⟩
    have hi : Irreducible p :=
      (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hp.isPrimitive).mpr hirr
    have hne : q * r ≠ 0 := hqr ▸ hp.ne_zero
    obtain ⟨hqn, hrn⟩ := mul_ne_zero_iff.mp hne
    have hd : p.natDegree = q.natDegree + r.natDegree := by
      rw [hqr, Polynomial.natDegree_mul hqn hrn]
    rcases hi.isUnit_or_isUnit hqr with hu | hu
    · exact hq.ne' (degree_zero_of_unit q hu)
    · have := degree_zero_of_unit r hu
      omega
  · intro h
    apply (irreducible_iff p hp hpos).mpr
    rintro ⟨a, b, ha, hb, hda, hdb, hab⟩
    refine h ⟨a, ⟨b, hab.symm⟩, hda, ?_⟩
    rw [← hab, ha.natDegree_mul hb]
    omega

end Q472.FieldModel.Gauss
