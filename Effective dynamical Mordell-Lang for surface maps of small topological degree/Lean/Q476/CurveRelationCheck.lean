import Q476.CurveRelation
import Q476.AlgoEncoding

/-! Finite tuples encode the auxiliary dynamics. -/

namespace Q476.CurveRelationCheck

open Q476.Algo Q476.CurveRelation

variable {L Z : Type*} {d e : ℕ}

instance encodableClause {σ : Type} [Encodable σ] [Encodable L] :
    Encodable (Clause σ L) :=
  Encodable.ofLeftInjection
    (fun p : Clause σ L => (p.zeros, p.nonzeros))
    (fun p => some ⟨p.1, p.2⟩) (fun _ => rfl)

variable [Field L]

def atPoint (w : Fin e → L) : Clause (Fin e) L :=
  ⟨(List.finRange e).map fun i => .add (.var i) (.const (-w i)), []⟩

theorem atPoint_iff (w z : Fin e → L) :
    Clause.Holds (atPoint w) z ↔ z = w := by
  simp [Clause.Holds, atPoint, PolyExpr.value, ← sub_eq_add_neg, sub_eq_zero, funext_iff]

def listed (point : Z → Fin e → L) (S : List Z) : DNF (Fin e) L :=
  S.map fun z => atPoint (point z)

theorem listed_iff (point : Z → Fin e → L) (inj : Function.Injective point)
    (S : List Z) (z : Z) : DNF.Holds (listed point S) (point z) ↔ z ∈ S := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact (inj ((atPoint_iff _ _).mp h)).symm ▸ ht
  · intro h
    exact ⟨_, List.mem_map.mpr ⟨z, h, rfl⟩, (atPoint_iff _ _).mpr rfl⟩

variable [DecidableEq L]

def holds {σ : Type} (R : DNF σ L) (w : σ → L) : Bool :=
  R.any fun c => c.zeros.all (fun q => decide (q.value w = 0)) &&
    c.nonzeros.all (fun q => decide (q.value w ≠ 0))

theorem holds_iff {σ : Type} (R : DNF σ L) (w : σ → L) :
    holds R w = true ↔ DNF.Holds R w := by
  simp [holds, DNF.Holds, Clause.Holds, List.any_eq_true, List.all_eq_true]

variable [CharZero L] [Encodable L] [IsAlgClosed L]

def check (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x : NormalPoint L d)
    (point : Z → Fin e → L) (F : DNF (Fin e ⊕ Fin e) L)
    (R : DNF (Fin d ⊕ Fin e) L) (z : Z) (S : List Z) : Bool :=
  holds R (Sum.elim x.val (point z)) &&
    forward charts j C R F && targets charts r C R H (listed point S)

theorem sound (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (x p : ℕ → NormalPoint L d)
    (inside : ∀ n, DNF.Holds C (x n).val)
    (run : ∀ n, partialIterate (projectiveStep charts) j (x n) = some (x (n + 1)))
    (project : ∀ n, partialIterate (projectiveStep charts) r (x n) = some (p n))
    (point : Z → Fin e → L) (inj : Function.Injective point)
    (F : DNF (Fin e ⊕ Fin e) L) (f : Z → Z)
    (graph : ∀ y, DNF.Holds F (Sum.elim (point y) (point (f y))))
    (R : DNF (Fin d ⊕ Fin e) L) (z : Z) (S : List Z)
    (passed : check charts j r C H (x 0) point F R z S = true) :
    ∀ n, DNF.Holds H (p n).val → f^[n] z ∈ S := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, holds_iff, forward_iff, targets_iff] at passed
  have related (n : ℕ) : DNF.Holds R (Sum.elim (x n).val (point (f^[n] z))) := by
    induction n with
    | zero => exact passed.1.1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact passed.1.2 _ _ _ _ (inside n) (run n) ih (graph _)
  intro n hit
  exact (listed_iff point inj S _).mp (passed.2 _ _ _ (inside n) (project n) (related n) hit)

theorem realize {V : Type*} (charts : List (Fin d → PolyExpr (Fin d) L)) (j r : ℕ)
    (C H : DNF (Fin d) L) (point : Z → Fin e → L) (inj : Function.Injective point)
    (F : DNF (Fin e ⊕ Fin e) L) (f : Z → Z)
    (graph : ∀ z y, DNF.Holds F (Sum.elim (point z) y) ↔ y = point (f z))
    (ν : V → NormalPoint L d) (u : V → V) (t : V → Z)
    (next : ∀ v p, partialIterate (projectiveStep charts) j (ν v) = some p → ν (u v) = p)
    (semi : ∀ v, t (u v) = f (t v))
    (R : DNF (Fin d ⊕ Fin e) L)
    (image : ∀ x : NormalPoint L d, ∀ y : Fin e → L,
      DNF.Holds R (Sum.elim x.val y) ↔ ∃ v, ν v = x ∧ point (t v) = y)
    (finite : Set.Finite {v | ∃ p, partialIterate (projectiveStep charts) r (ν v) = some p ∧
      DNF.Holds H p.val}) (v₀ : V) :
    ∃ S, check charts j r C H (ν v₀) point F R (t v₀) S = true := by
  classical
  refine ⟨finite.toFinset.toList.map t, ?_⟩
  rw [check, Bool.and_eq_true, Bool.and_eq_true, holds_iff, forward_iff, targets_iff]
  refine ⟨⟨(image _ _).mpr ⟨v₀, rfl, rfl⟩, ?_⟩, ?_⟩
  · intro x p y w _ run rel transition
    obtain ⟨v, rfl, rfl⟩ := (image x y).mp rel
    apply (image _ _).mpr
    refine ⟨u v, next v p run, ?_⟩
    rw [semi, (graph _ _).mp transition]
  · intro x p y _ run rel hit
    obtain ⟨v, rfl, rfl⟩ := (image x y).mp rel
    apply (listed_iff _ inj _ _).mpr
    exact List.mem_map.mpr ⟨v, Finset.mem_toList.mpr
      (finite.mem_toFinset.mpr ⟨p, run, hit⟩), rfl⟩

end Q476.CurveRelationCheck
