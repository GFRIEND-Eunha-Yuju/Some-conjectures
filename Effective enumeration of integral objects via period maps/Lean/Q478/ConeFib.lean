import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Field.Basic

namespace Q478.Cone

variable {K : Type*} [Field K]

def onCone (p : K × K × K × K × K) : Prop :=
  p.2.2.2.1 ^ 2 = p.2.1 ^ 2 + p.2.2.1 ^ 2 ∧
  p.2.2.2.2 ^ 2 = p.2.1 ^ 2 + 2 * p.2.2.1 ^ 2

def coneParams (p : K × K × K × K × K) : K × K × K :=
  (p.1 * (1 - p.1), p.2.1 ^ 2 + 3, p.2.2.1 ^ 2 + 4)

private theorem sign_pair {x y : K} (h : x ^ 2 = y ^ 2) :
    x ∈ ({y, -y} : Set K) := by
  have e : (x - y) * (x + y) = 0 := by
    calc
      _ = x ^ 2 - y ^ 2 := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases mul_eq_zero.mp e with h₁ | h₂
  · exact Or.inl (sub_eq_zero.mp h₁)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h₂)

omit [Field K] in
private theorem pair_finite (x y : K) : ({x, y} : Set K).Finite :=
  (Set.finite_singleton y).insert x

private theorem finite_box {α β : Type*} {s : Set α} {t : Set β}
    (hs : s.Finite) (ht : t.Finite) :
    {p : α × β | p.1 ∈ s ∧ p.2 ∈ t}.Finite := by
  refine (hs.biUnion (fun x _ => ht.image (Prod.mk x))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  exact Set.mem_iUnion₂.mpr ⟨x, hx, y, hy, rfl⟩

theorem cone_fiber_finite (y : K × K × K) :
    {p | onCone p ∧ coneParams p = y}.Finite := by
  by_cases h : ∃ p, onCone p ∧ coneParams p = y
  · obtain ⟨⟨t, a, b, c, d⟩, ⟨hc, hd⟩, rfl⟩ := h
    refine (finite_box (pair_finite t (1 - t)) (finite_box (pair_finite a (-a))
      (finite_box (pair_finite b (-b)) (finite_box (pair_finite c (-c))
        (pair_finite d (-d)))))).subset ?_
    rintro ⟨u, i, j, k, l⟩ ⟨⟨hk, hl⟩, he⟩
    simp only [coneParams, Prod.mk.injEq, add_left_inj] at he
    obtain ⟨hu, hi, hj⟩ := he
    change c ^ 2 = a ^ 2 + b ^ 2 at hc
    change d ^ 2 = a ^ 2 + 2 * b ^ 2 at hd
    change k ^ 2 = i ^ 2 + j ^ 2 at hk
    change l ^ 2 = i ^ 2 + 2 * j ^ 2 at hl
    rw [hi, hj, ← hc] at hk
    rw [hi, hj, ← hd] at hl
    refine ⟨?_, sign_pair hi, sign_pair hj, sign_pair hk, sign_pair hl⟩
    have e : (u - t) * (u - (1 - t)) = 0 := by
      calc
        _ = t * (1 - t) - u * (1 - u) := by ring
        _ = 0 := sub_eq_zero.mpr hu.symm
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  · exact Set.finite_empty.subset (fun p hp => (h ⟨p, hp⟩).elim)

theorem cone_preimage_finite {S : Set (K × K × K)} (hS : S.Finite) :
    {p | onCone p ∧ coneParams p ∈ S}.Finite := by
  refine (hS.biUnion (fun y _ => cone_fiber_finite y)).subset ?_
  intro p hp
  exact Set.mem_iUnion₂.mpr ⟨coneParams p, hp.2, hp.1, rfl⟩

end Q478.Cone
