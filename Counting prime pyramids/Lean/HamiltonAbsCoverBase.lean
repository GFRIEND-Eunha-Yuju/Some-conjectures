import HamiltonBase
namespace Q404
open scoped Classical
variable {α : Type} [DecidableEq α]

structure Cover (E : α → α → Prop) (K : Finset (α × α)) (d : ℕ) : Prop where
  distinct : ∀ p ∈ K, p.1 ≠ p.2
  disjoint : ∀ p ∈ K, ∀ q ∈ K, p ≠ q → Disjoint ({p.1,p.2} : Finset α) {q.1,q.2}
  covers : ∀ x y : α, d ≤ (K.filter (fun p => E p.1 x ∧ E y p.2)).card
end Q404
