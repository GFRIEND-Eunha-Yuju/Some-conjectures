import Mathlib
import Q473.Rank.Restriction
import Q473.Rank.QuotientBound
import Q473.PrimeBridge.Coordinates
import Q473.PrimeBridge.Reduction
import Q473.PrimeBridge.Transport

namespace Q473.PrimeBridge
open Q473.Rank Q473.Limit Q473.GroupTheory

variable {g : ℕ} {T : Type} [Fintype T] {S : T → Type} [∀ t, Fintype (S t)]
  {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def QuotientData {σ N I : Type} [Fintype σ] [Fintype N] [Fintype I]
    (A : σ → Matrix N N ℤ) (C : ℕ) (W : Submodule (ZMod p) (I × N → ZMod p)) : Prop :=
  ∃ (q q' α : Module.End ℤ_[p] (I × N → ℤ_[p])) (a : ℕ) (c : I → I → σ → ℤ_[p]),
    (∀ x, q' (q x) = (p ^ 1) • x) ∧ (∀ y, q (q' y) = (p ^ 1) • y) ∧
    Nat.card ((I × N → ℤ_[p]) ⧸ LinearMap.range α) = p ^ a ∧ p ^ a ≤ C ∧
    (∀ x, torsionReduction (p ^ 1) q
      ((multipleLattice ℤ_[p] (I × N → ℤ_[p]) (p ^ 1)).mkQ x) = 0 ↔
      (fun i => PadicInt.toZMod (x i)) ∈ W) ∧
    (∀ x, integralBlockAction A (RingHom.id ℤ_[p]) c x = q' (α x))

def StableQuotients {N : Type} [Fintype N] [DecidableEq N]
    (A : ∀ t, S t → Matrix N N ℤ) (C : ℕ) (ρ : G →* Matrix N N (ZMod p)) : Prop :=
  ∀ H : Subgroup G, H.index ≤ solvableLineBound (Fintype.card N) →
    ∃ (t : T) (ρ' : G →* Matrix N N (ZMod p)) (P Q : Matrix N N (ZMod p)),
      Q * P = 1 ∧ (∀ u ∈ H, P * ρ u = ρ' u * P) ∧
      ∀ r : ℕ, r ≤ Fintype.card N →
      ∀ W : Submodule (ZMod p) (Fin r × N → ZMod p),
      (∀ u ∈ H, Set.MapsTo (diagonalBlocks (I := Fin r) (ρ' u))
        (W : Set (Fin r × N → ZMod p)) (W : Set (Fin r × N → ZMod p))) →
      QuotientData (A t) C W

theorem uniform_prime_bound
    (A : ∀ t, S t → Matrix (Fin (2*g)) (Fin (2*g)) ℤ)
    (hsplit : ∀ t (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (x : S t → K),
      HasRepeatedBlocks (linComb (A t) x)) (C : ℕ) :
    ∃ B : ℕ, ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G]
      (ρ : G →* Matrix (Fin (2*g)) (Fin (2*g)) (ZMod p)), StableQuotients A C ρ →
      ∀ x : Fin (2*g) → ZMod p, x ≠ 0 → ∀ h : ℕ,
        (∀ u ∈ Subgroup.derivedSeries G h, (ρ u).mulVec x = x) → p ≤ B := by
  obtain ⟨B, hb⟩ := quotient_line_bound (D := fun _ => Fin (2*g)) A hsplit C
  refine ⟨B, ?_⟩
  intro p hp G _ _ ρ hq x hx h hfix
  haveI : Nonempty (Fin (2*g)) := by
    by_contra hn
    exact hx (funext fun i => (hn ⟨i⟩).elim)
  obtain ⟨H, hH, L, r, hr, β, v, W, hv, hs, hl⟩ :=
    stable_power_of_derived_fix ρ x hx h hfix _ le_rfl
  obtain ⟨t, ρ', P, Q, hQP, hi, hd⟩ := hq H hH
  obtain ⟨W', hv', hs', hl'⟩ := transport_stable_power H ρ ρ' P Q hQP hi β v W hv hs hl
  obtain ⟨q, q', α, a, c, hleft, hright, hc, hbound, hk, hm⟩ := hd r hr W' hs'
  let D := Fin r × Fin (2*g)
  let π := modCoords p D
  have hcancel : Function.Injective (fun x : D → ℤ_[p] => (p ^ 1) • x) := by
    intro x y hxy
    funext i
    have he : (p ^ 1) • x i = (p ^ 1) • y i := congrFun hxy i
    rw [nsmul_eq_mul, nsmul_eq_mul] at he
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (pow_ne_zero 1 hp.out.ne_zero)) he
  refine hb p 1 a ℤ_[p] (D → ℤ_[p]) (D → ℤ_[p]) q q' α hp.out.one_lt hcancel
    hleft hright hc hbound t (ZMod p) L (Fin r) β
    (fun i j a b => linComb (A t) (fun s => PadicInt.toZMod (c i j s)) a b)
    (fun i j => ⟨fun s => PadicInt.toZMod (c i j s), fun _ _ => rfl⟩)
    π (combineBlocks β ∘ π) (modCoords_surjective p D) ?_ _ hv' ?_
  · intro z
    obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective z
    unfold π
    rw [Function.comp_apply, torsionReduction_mk, LinearMap.comp_apply, ← hm,
      modCoords_mk, modCoords_mk]
    exact reduce_integral_action (A t) c β y
  · rw [Set.image_comp, ← hl']
    congr 1
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective u
      unfold π
      rw [modCoords_mk]
      exact (hk y).mp hu
    · intro hz
      obtain ⟨u, rfl⟩ := modCoords_surjective p D z
      refine ⟨u, ?_, rfl⟩
      obtain ⟨y, rfl⟩ := (multipleLattice ℤ_[p] (D → ℤ_[p]) (p ^ 1)).mkQ_surjective u
      rw [modCoords_mk] at hz
      exact (hk y).mpr hz

end Q473.PrimeBridge
