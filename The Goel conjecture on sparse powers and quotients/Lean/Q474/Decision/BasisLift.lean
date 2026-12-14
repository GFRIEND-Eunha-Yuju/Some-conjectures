import Q474.Decision.CodedMerge

namespace Q474.Decision.FieldCode

variable {G : Type*} [CommGroup G] {n k w B : ℕ}

theorem word_powers (x : Fin n → G) (w : ℕ) (u : Fin n → ℤ) :
    groupWord (fun i => x i ^ w) u = groupWord x u ^ w := by
  rw [groupWord, groupWord, ← Finset.prod_pow]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem basis_lifts {x : Fin n → G} {y : Fin k → G}
    (h : WordBasis (fun i => x i ^ w) y B) :
    ∃ z : Fin k → G, (∀ j, z j ^ w = y j) ∧
      (∀ u, groupWord z u = 1 → u = 0) ∧ WordsWithin x z B := by
  choose v hv he using h.2.1
  let z := fun j => groupWord x (v j)
  have hz (j : Fin k) : z j ^ w = y j := (word_powers x w (v j)).symm.trans (he j)
  refine ⟨z, hz, ?_, fun j => ⟨v j, hv j, rfl⟩⟩
  intro u hu
  apply h.1
  have hy : (fun j => z j ^ w) = y := funext hz
  rw [← hy, word_powers, hu, one_pow]

variable {K : Type*} [Field K] [NumberField K] {a : K}
  {rel : List Rational.Code} {x : Fin n → Kˣ} {y : Fin k → Kˣ}

theorem basisCharacter_lift (h : WordBasis (fun i => x i ^ w) y B)
    (g : Multiplicative (Fin k → ℤ)) :
    ∃ z : Kˣ, basisCharacter y g = z ^ w := by
  obtain ⟨z, hz, _⟩ := basis_lifts h
  refine ⟨groupWord z g.toAdd, ?_⟩
  change groupWord y g.toAdd = _
  rw [← word_powers, show (fun j => z j ^ w) = y from funext hz]

theorem basisCharacter_rootCodes (hgen : IntermediateField.adjoin ℚ ({a} : Set K) = ⊤)
    (ha : IsIntegral ℤ a) (hr : Rational.Relation a rel) (hw : 0 < w)
    (h : WordBasis (fun i => x i ^ w) y B) (g : Multiplicative (Fin k → ℤ))
    {p : Code} (hp : Represents a p (basisCharacter y g : K)) :
    ∃ q ∈ rootCodes (rel, w, p), ∃ z : K, Represents a q z ∧ z ≠ 0 ∧
      (basisCharacter y g : K) = z ^ w := by
  obtain ⟨v, hv⟩ := basisCharacter_lift h g
  have hx : ∃ z : K, z ^ w = (basisCharacter y g : K) :=
    ⟨v, by rw [hv, Units.val_pow_eq_pow_val]⟩
  obtain ⟨q, hq⟩ := (rootCodes_nonempty (u := (rel, w, p)) hgen ha hr hw hp).mpr hx
  obtain ⟨z, hz, he⟩ := rootCodes_correct (u := (rel, w, p)) hgen hr hw hp hq
  refine ⟨q, hq, z, hz, ?_, he.symm⟩
  intro hzero
  apply (basisCharacter y g).ne_zero
  rw [← he, hzero]
  exact zero_pow hw.ne'

end Q474.Decision.FieldCode
