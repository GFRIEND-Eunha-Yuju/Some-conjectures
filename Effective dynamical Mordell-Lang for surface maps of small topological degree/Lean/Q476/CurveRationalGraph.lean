import Q476.CurveRelationCheck

/-! A graph described by fractions away from finitely many places is
constructible. At a bad point of the base all branches are restored. -/

namespace Q476.CurveRationalGraph

open Q476.Algo Q476.CurveRelationCheck Filter

variable {V L : Type*} [Field L] {d e : ℕ}

def fractions (p q : Fin e → PolyExpr (Fin d) L) : DNF (Fin d ⊕ Fin e) L :=
  [⟨(List.finRange e).map fun i =>
      .add (.mul (.var (.inr i)) ((q i).reindex Sum.inl))
        (.mul (.const (-1)) ((p i).reindex Sum.inl)), []⟩]

theorem fractions_iff (p q : Fin e → PolyExpr (Fin d) L) (x : Fin d → L)
    (y : Fin e → L) :
    DNF.Holds (fractions p q) (Sum.elim x y) ↔
      ∀ i, y i * (q i).value x = (p i).value x := by
  simp [fractions, DNF.Holds, Clause.Holds, PolyExpr.value, PolyExpr.value_reindex,
    ← sub_eq_add_neg, sub_eq_zero]

def pair (x : Fin d → L) (y : Fin e → L) : Clause (Fin d ⊕ Fin e) L :=
  Clause.combine ((atPoint x).rename Sum.inl) ((atPoint y).rename Sum.inr)

theorem pair_iff (x a : Fin d → L) (y b : Fin e → L) :
    Clause.Holds (pair x y) (Sum.elim a b) ↔ a = x ∧ b = y := by
  simp only [pair, Clause.holds_combine, Clause.holds_rename, atPoint_iff,
    Sum.elim_inl, Sum.elim_inr]

theorem finite_graph (ν : V → NormalPoint L d) (t : V → Fin e → L) (B : Set V)
    (hB : B.Finite) :
    ∃ R : DNF (Fin d ⊕ Fin e) L, ∀ x : NormalPoint L d, ∀ y,
      DNF.Holds R (Sum.elim x.val y) ↔ ∃ v ∈ B, ν v = x ∧ t v = y := by
  classical
  refine ⟨hB.toFinset.toList.map (fun v => pair (ν v).val (t v)), ?_⟩
  intro x y
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    obtain ⟨a, b⟩ := (pair_iff _ _ _ _).mp h
    exact ⟨v, hB.mem_toFinset.mp (Finset.mem_toList.mp hv), Subtype.ext a.symm, b.symm⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    refine ⟨pair (ν v).val (t v), List.mem_map.mpr ⟨v, ?_, rfl⟩,
      (pair_iff _ _ _ _).mpr ⟨rfl, rfl⟩⟩
    exact Finset.mem_toList.mpr (hB.mem_toFinset.mpr hv)

def Rational (ν : V → NormalPoint L d) (t : V → L) : Prop :=
  ∃ p q : PolyExpr (Fin d) L, ∀ᶠ v in cofinite,
    q.value (ν v).val ≠ 0 ∧ t v = p.value (ν v).val / q.value (ν v).val

theorem exists_relation (ν : V → NormalPoint L d) (t : V → Fin e → L)
    (C : DNF (Fin d) L)
    (image : ∀ x : NormalPoint L d, DNF.Holds C x.val ↔ ∃ v, ν v = x)
    (fibers : ∀ x, Set.Finite {v | ν v = x})
    (rational : ∀ i, Rational ν (fun v => t v i)) :
    ∃ R : DNF (Fin d ⊕ Fin e) L, ∀ x : NormalPoint L d, ∀ y,
      DNF.Holds R (Sum.elim x.val y) ↔ ∃ v, ν v = x ∧ t v = y := by
  classical
  unfold Rational at rational
  choose p q hp using rational
  have good : ∀ᶠ v in cofinite, ∀ i, (q i).value (ν v).val ≠ 0 ∧
      t v i = (p i).value (ν v).val / (q i).value (ν v).val :=
    eventually_all.mpr hp
  let B := {v | ¬ ∀ i, (q i).value (ν v).val ≠ 0 ∧
      t v i = (p i).value (ν v).val / (q i).value (ν v).val}
  have finite : B.Finite := good
  have small := finite.image ν
  have pull : (ν ⁻¹' (ν '' B)).Finite := by
    apply (small.biUnion (fun x _ => fibers x)).subset
    intro v hv
    exact Set.mem_iUnion.mpr ⟨ν v, Set.mem_iUnion.mpr ⟨hv, rfl⟩⟩
  obtain ⟨patch, hpatch⟩ := finite_graph ν t _ pull
  let bad := listed (fun x : NormalPoint L d => x.val) small.toFinset.toList
  have bad_iff (x : NormalPoint L d) : DNF.Holds bad x.val ↔ x ∈ ν '' B := by
    exact (listed_iff _ Subtype.val_injective _ x).trans
      (Finset.mem_toList.trans small.mem_toFinset)
  refine ⟨DNF.inter (DNF.rename Sum.inl (DNF.inter C (DNF.compl bad)))
    (fractions p q) ++ patch, ?_⟩
  intro x y
  rw [DNF.holds_append, DNF.holds_inter, DNF.holds_rename, DNF.holds_inter,
    DNF.holds_compl, fractions_iff, hpatch]
  change (((DNF.Holds C x.val ∧ ¬ DNF.Holds bad x.val) ∧ _) ∨ _) ↔ _
  rw [image x, bad_iff x]
  constructor
  · rintro (⟨⟨⟨v, rfl⟩, outside⟩, eq⟩ | ⟨v, _, vx, vy⟩)
    · have h : v ∉ B := fun hv => outside ⟨v, hv, rfl⟩
      have spec := not_not.mp h
      refine ⟨v, rfl, funext fun i => ?_⟩
      exact (spec i).2.trans ((eq_div_iff (spec i).1).mpr (eq i)).symm
    · exact ⟨v, vx, vy⟩
  · rintro ⟨v, rfl, rfl⟩
    by_cases inside : ν v ∈ ν '' B
    · exact Or.inr ⟨v, inside, rfl, rfl⟩
    have h : v ∉ B := fun hv => inside ⟨v, hv, rfl⟩
    have spec := not_not.mp h
    exact Or.inl ⟨⟨⟨v, rfl⟩, inside⟩, fun i => (eq_div_iff (spec i).1).mp (spec i).2⟩

end Q476.CurveRationalGraph
