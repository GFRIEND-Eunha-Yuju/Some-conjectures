import Mathlib

/-!
Branch formulas for multiplication by a natural number on projective points.
The coefficient ring may be a ring of polynomial codes. Only the list of
subtraction formulas and the two input vectors are used in the recursion.
Correctness is checked separately at each specialization into a field.
-/

namespace Q472.Abelian.Formula

variable {d : ℕ} {R L G : Type*} [CommRing R] [Field L] [AddCommGroup G]

/-- Retain the full path condition when extending a branch. -/
def bindGuard (bs : List (R × (Fin d → R)))
    (next : (Fin d → R) → List (R × (Fin d → R))) :
    List (R × (Fin d → R)) :=
  bs.flatMap fun b => (next b.2).map fun c => (b.1 * c.1, c.2)

/-- Start at the origin and form X - (O - [m]X) at each step. -/
def multiples (sub : (Fin d → R) → (Fin d → R) → List (R × (Fin d → R)))
    (O X : Fin d → R) : ℕ → List (R × (Fin d → R))
  | 0 => [(1, O)]
  | m + 1 => bindGuard (bindGuard (multiples sub O X m) (sub O)) (sub X)

/-- There is a valid branch, and every valid output represents the point. -/
def Correct (ev : R →+* L) (rep : (Fin d → L) → G → Prop)
    (bs : List (R × (Fin d → R))) (P : G) : Prop :=
  (∃ b ∈ bs, ev b.1 ≠ 0) ∧ ∀ b ∈ bs, ev b.1 ≠ 0 → rep (ev ∘ b.2) P

/-- Subtraction need only work on pairs representing actual group points. -/
def SubCorrect (ev : R →+* L) (rep : (Fin d → L) → G → Prop)
    (sub : (Fin d → R) → (Fin d → R) → List (R × (Fin d → R))) : Prop :=
  ∀ (A B : Fin d → R) (U V : G),
    rep (ev ∘ A) U → rep (ev ∘ B) V → Correct ev rep (sub A B) (U - V)

variable {ev : R →+* L} {rep : (Fin d → L) → G → Prop}

theorem bindGuard_correct {bs : List (R × (Fin d → R))}
    {next : (Fin d → R) → List (R × (Fin d → R))} {P Q : G}
    (hbs : Correct ev rep bs P)
    (hnext : ∀ A : Fin d → R, rep (ev ∘ A) P → Correct ev rep (next A) Q) :
    Correct ev rep (bindGuard bs next) Q := by
  constructor
  · obtain ⟨b, hb, hbvalid⟩ := hbs.1
    obtain ⟨c, hc, hcvalid⟩ := (hnext b.2 (hbs.2 b hb hbvalid)).1
    refine ⟨(b.1 * c.1, c.2), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    · change ev (b.1 * c.1) ≠ 0
      rw [map_mul]
      exact mul_ne_zero hbvalid hcvalid
  · intro a ha havalid
    obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hab
    change ev (b.1 * c.1) ≠ 0 at havalid
    rw [map_mul, mul_ne_zero_iff] at havalid
    exact (hnext b.2 (hbs.2 b hb havalid.1)).2 c hc havalid.2

theorem multiples_correct
    {sub : (Fin d → R) → (Fin d → R) → List (R × (Fin d → R))}
    {O X : Fin d → R} {P : G}
    (hsub : SubCorrect ev rep sub) (hO : rep (ev ∘ O) 0)
    (hX : rep (ev ∘ X) P) (m : ℕ) :
    Correct ev rep (multiples sub O X m) (m • P) := by
  induction m with
  | zero =>
    rw [multiples, zero_smul]
    constructor
    · exact ⟨(1, O), List.mem_singleton.mpr rfl, by simp⟩
    · intro b hb _
      obtain rfl := List.mem_singleton.mp hb
      exact hO
  | succ m ih =>
    rw [multiples]
    have hneg : Correct ev rep (bindGuard (multiples sub O X m) (sub O)) (0 - m • P) :=
      bindGuard_correct ih (fun A hA => hsub O A 0 (m • P) hO hA)
    have hstep := bindGuard_correct (next := sub X) (Q := P - (0 - m • P))
      hneg (fun A hA => hsub X A P (0 - m • P) hX hA)
    rw [zero_sub, sub_neg_eq_add, add_comm P (m • P)] at hstep
    rw [succ_nsmul]
    exact hstep

end Q472.Abelian.Formula
