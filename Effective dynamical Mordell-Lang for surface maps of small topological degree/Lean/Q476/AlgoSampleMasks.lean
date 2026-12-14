import Q476.AlgoSampleOracle
import Q476.AlgoMasks

/-! A sample determining products detects simultaneous nonvanishing on the
union of the components. The polynomial families may be dependent. -/

namespace Q476.Algo.SampleOracle

variable {K C : Type*} [Field K] {d l m : ℕ}
  (F : DNF (Fin d) K) (A : Fin l → PolyExpr (Fin d) K)
  (B : Fin m → PolyExpr (Fin d) K)

def support (p : Fin m → K) : Set (NormalPoint K d) :=
  {y | eval B y.val p ≠ 0}

/-- Checking products of individual generators suffices. -/
theorem pair_products
    (products : ∀ i j, ∃ a, ∀ x, DNF.Holds F x →
      eval A x a = (B i).value x * (B j).value x) (p q : Fin m → K) :
    ∃ a, ∀ x, DNF.Holds F x → eval A x a = eval B x p * eval B x q := by
  choose a ha using products
  refine ⟨∑ i, ∑ j, (p i * q j) • a i j, ?_⟩
  intro x hx
  rw [map_sum, eval_apply B x p, eval_apply B x q, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, smul_eq_mul, ha i j x hx]
  ring

theorem triple_products
    (products : ∀ i j k, ∃ a, ∀ x, DNF.Holds F x →
      eval A x a = (B i).value x * ((B j).value x * (B k).value x))
    (p q r : Fin m → K) :
    ∃ a, ∀ x, DNF.Holds F x → eval A x a = eval B x p * (eval B x q * eval B x r) := by
  choose a ha using products
  refine ⟨∑ i, ∑ j, ∑ k, (p i * q j * r k) • a i j k, ?_⟩
  intro x hx
  rw [map_sum, eval_apply B x p, eval_apply B x q, eval_apply B x r, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul, smul_eq_mul, ha i j k x hx]
  ring

variable [DecidableEq K] [Encodable K] [CharZero K] [IsAlgClosed K]
  (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)

def normalSample (s : Fin (points F A).length) : NormalPoint K d :=
  ⟨(points F A).get s, normal _ ((points_spec F A).2.1 _ (List.get_mem _ s))⟩

theorem normalSample_mem (s : Fin (points F A).length) :
    DNF.Holds F (normalSample F A normal s).val :=
  (points_spec F A).2.1 _ (List.get_mem _ s)

variable (part : C → Set (NormalPoint K d))
  (cover : ∀ y : NormalPoint K d, DNF.Holds F y.val ↔ ∃ c, y ∈ part c)

include cover

theorem detects (f : (Fin d → K) → K)
    (represented : ∃ a, ∀ x, DNF.Holds F x → eval A x a = f x) :
    (∃ s, f (normalSample F A normal s).val ≠ 0) ↔
      ∃ c, ∃ y ∈ part c, f y.val ≠ 0 := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨c, hc⟩ := (cover _).mp (normalSample_mem F A normal s)
    exact ⟨c, _, hc, hs⟩
  · rintro ⟨c, y, hy, hne⟩
    obtain ⟨a, ha⟩ := represented
    have hF := (cover y).mpr ⟨c, hy⟩
    by_contra miss
    apply hne
    rw [← ha y.val hF, eval_apply]
    refine ((points_spec F A).2.2 a).mp ?_ y.val hF
    intro x hx
    rw [← eval_apply A x a, ha x ((points_spec F A).2.1 x hx)]
    obtain ⟨s, rfl⟩ := List.mem_iff_get.mp hx
    by_contra hn
    exact miss ⟨s, hn⟩

theorem pair
    (prod₂ : ∀ p q, ∃ a, ∀ x, DNF.Holds F x → eval A x a = eval B x p * eval B x q)
    (p q : Fin m → K) :
    (∃ s, normalSample F A normal s ∈ support B p ∧ normalSample F A normal s ∈ support B q) ↔
      ∃ c, ∃ y ∈ part c, y ∈ support B p ∧ y ∈ support B q := by
  simpa only [support, Set.mem_setOf_eq, mul_ne_zero_iff] using
    detects F A normal part cover (fun x => eval B x p * eval B x q) (prod₂ p q)

theorem triple
    (prod₃ : ∀ p q r, ∃ a, ∀ x, DNF.Holds F x →
      eval A x a = eval B x p * (eval B x q * eval B x r))
    (p q r : Fin m → K) :
    (∃ s, normalSample F A normal s ∈ support B p ∧ normalSample F A normal s ∈ support B q ∧
      normalSample F A normal s ∈ support B r) ↔
      ∃ c, ∃ y ∈ part c, y ∈ support B p ∧ y ∈ support B q ∧ y ∈ support B r := by
  simpa only [support, Set.mem_setOf_eq, mul_ne_zero_iff] using
    detects F A normal part cover (fun x => eval B x p * (eval B x q * eval B x r))
      (prod₃ p q r)

end Q476.Algo.SampleOracle
