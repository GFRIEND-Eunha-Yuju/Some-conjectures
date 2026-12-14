import Q476.UnitIdeal
namespace Q476.Algo

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] [Encodable K] {n : ℕ}
namespace ZeroSearch

def candidate (n : ℕ) (c : ℕ) : Fin n → K :=
  fun i => ((Encodable.decode (α := List K) c).getD [])[i.val]?.getD 0

theorem complete (x : Fin n → K) : ∃ c, candidate n c = x := by
  refine ⟨Encodable.encode (List.ofFn x), ?_⟩
  funext i
  simp [candidate, Encodable.encodek, List.getElem?_eq_getElem, i.isLt]

variable (F : List (PolyExpr (Fin n) K))

def found (c : ℕ) : Bool := F.all fun p => decide (p.value (candidate n c) = 0)

def excluded (c : ℕ) : Bool :=
  (UnitIdeal.combination F ((Encodable.decode (α := List (UnitIdeal.Code n K)) c).getD [])).identicalZero

theorem found_iff (c : ℕ) :
    found F c = true ↔ ∀ p ∈ F, p.value (candidate n c) = 0 := by
  simp [found]

theorem excluded_iff [IsAlgClosed K] :
    (∃ c, excluded F c = true) ↔ ¬ ∃ x : Fin n → K, ∀ p ∈ F, p.value x = 0 := by
  rw [UnitIdeal.no_point_iff]
  simp only [excluded, PolyExpr.identicalZero_iff]
  constructor
  · rintro ⟨c,h⟩
    exact ⟨_, h⟩
  · rintro ⟨a,h⟩
    refine ⟨Encodable.encode a, ?_⟩
    simpa [Encodable.encodek] using h

theorem stops [IsAlgClosed K] : ∃ c, (found F c || excluded F c) = true := by
  by_cases h : ∃ x : Fin n → K, ∀ p ∈ F, p.value x = 0
  · obtain ⟨x,hx⟩ := h
    obtain ⟨c,hc⟩ := complete x
    have hf : found F c = true := (found_iff F c).mpr (by rw [hc]; exact hx)
    exact ⟨c, by simp [hf]⟩
  · obtain ⟨c,hc⟩ := (excluded_iff F).mpr h
    exact ⟨c, by simp [hc]⟩

end ZeroSearch
open ZeroSearch
variable [IsAlgClosed K]

def zeroSystem (F : List (PolyExpr (Fin n) K)) : Bool :=
  found F (Nat.find (stops F))

theorem zeroSystem_iff (F : List (PolyExpr (Fin n) K)) :
    zeroSystem F = true ↔ ∃ x : Fin n → K, ∀ p ∈ F, p.value x = 0 := by
  constructor
  · intro h
    exact ⟨_, (found_iff F _).mp h⟩
  · intro h
    unfold zeroSystem
    suffices ∀ c, (found F c || excluded F c) = true → found F c = true from
      this _ (Nat.find_spec (stops F))
    intro c hc
    have hn : excluded F c ≠ true := fun hb => (excluded_iff F).mp ⟨c, hb⟩ h
    simpa [Bool.eq_false_iff.mpr hn] using hc

end Q476.Algo

