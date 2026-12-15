import Q478.CoverTransport
import Mathlib

open Q478.Cover
namespace Positive
noncomputable section
variable {C G : Type} [Group G] {k : C → ℕ}

def monodromyWord {n : ℕ} (T : Fin n → G) (a : Fin n → ℕ) : G :=
  (List.ofFn fun i => T i ^ a i).prod

def SeparatesShortWords (T : (c : C) → Fin (k c) → G) (m : ℕ) (q : FiniteImage G) : Prop :=
  ∀ c (a : Fin (k c) → Fin m), boundaryWord (T c) a ≠ 1 →
    ∀ g : G, ∀ x : q.carrier, q.map (g * boundaryWord (T c) a * g⁻¹) * x ≠ x

theorem depth_of_fixed {T : (c : C) → Fin (k c) → G} {m : ℕ} {q : FiniteImage G}
    (h : SeparatesShortWords T m q) (c : C) (a : Fin (k c) → ℕ)
    (hn : monodromyWord (T c) a ≠ 1) (g : G) (x : q.carrier)
    (hx : q.map (g * monodromyWord (T c) a * g⁻¹) * x = x) :
    m ≤ ∑ i, a i := by
  by_contra! ht
  have ha (i : Fin (k c)) : a i < m :=
    lt_of_le_of_lt (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) ht
  exact h c (fun i => ⟨a i,ha i⟩) hn g x hx

theorem transport_depth {I A : Type} {J : I → Type} {K n : Type}
    [Field K] [Fintype n] [DecidableEq n] [Fintype C]
    [Finite I] [∀ i, Finite (J i)] [Finite A]
    (localGen : ∀ i : I, J i → (Matrix n n K)ˣ) (arrow : A → (Matrix n n K)ˣ)
    (T : (c : C) → Fin (k c) → transportSubgroup localGen arrow) (m : ℕ) :
    ∃ q : FiniteImage (transportSubgroup localGen arrow), SeparatesShortWords T m q := by
  obtain ⟨q,h,_⟩ := transport_boundary_cover localGen arrow k m T (MonoidHom.id _)
  exact ⟨q,h⟩

#print axioms depth_of_fixed
#print axioms transport_depth
end
end Positive
