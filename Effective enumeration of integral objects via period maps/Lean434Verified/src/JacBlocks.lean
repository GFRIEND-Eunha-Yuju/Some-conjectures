import JacPositive
import LiteralGuarded

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.EffectiveVojta
open MvPolynomial

namespace Bridge434.Jac

set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}} {π : X ⟶ Sp k}
    {σ β r : Type} [Fintype r] [DecidableEq r] {n m : ℕ}

/-- The block index is retained before list mapping, so coincident
polynomial lists do not require a unique decoding. -/
theorem positive_blocks (h : SmoothN π n) (P : Patch π) (α : k) (y : X.pt K)
    (s : σ → X.Raw) (ρ : r ⊕ Fin n ≃ σ) (t : r ⊕ Fin n → X.Raw)
    (i : r ⊕ Fin n) (b : Fin n → r ⊕ Fin n)
    (hi : IsUnit (s (ρ i) y.support)) (ht : t i y.support = 1)
    (hs : ∀ j, s (ρ j) y.support = s (ρ i) y.support * t j y.support)
    (hz : π.Chart y.support (fun j => t (b j) y.support))
    (e : Fin m ≃ (Fin n → (r ⊕ Fin n) × (r ⊕ Fin n)))
    (blocks : List β) (q : β → Fin m → Poly)
    (g : β → r → MvPolynomial (r ⊕ Fin n) k) :
    letI := (π.spOs y.support).toAlgebra
    let z := fun j => t j y.support
    let G := fun l => (Matrix.of fun a j => aeval z (pderiv j (g l a))).map y.evalOs
    (∀ l ∈ blocks, ∀ a, aeval z (g l a) = 0) →
    (∃ l ∈ blocks, ∃ a : r → r ⊕ Fin n, ((G l).submatrix id a).det ≠ 0) →
    (∀ l ∈ blocks, ∀ j, (q l j).eval (algebraMap k K α) (P.coord y) =
       (stack (G l) (pairRows (y.evalOs ∘ z) (e j))).det) →
    (∃ p ∈ blocks.map q, ∃ j, (p j).eval (algebraMap k K α) (P.coord y) ≠ 0) ∧
    ∀ p ∈ blocks.map q, (∃ j, (p j).eval (algebraMap k K α) (P.coord y) ≠ 0) →
      ∃ c : K, c ≠ 0 ∧ ∀ j, (p j).eval (algebraMap k K α) (P.coord y) =
        c * y.eval (rawVolume h (s ∘ ρ) (e j)) := by
  letI := (π.spOs y.support).toAlgebra
  intro z G hg hm he
  have block (l : β) (hl : l ∈ blocks) :=
    positive_block h y.support y.evalOs (s ∘ ρ) t i b hi ht hs hz e (g l) (hg l hl)
  constructor
  · obtain ⟨l, hl, hm'⟩ := hm
    obtain ⟨j, hj⟩ := (block l hl).1 hm'
    exact ⟨q l, List.mem_map.mpr ⟨l, hl, rfl⟩, j, by rw [he l hl j]; exact hj⟩
  · intro p hp hn
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj⟩ := hn
    rw [he l hl j] at hj
    obtain ⟨c, hc, hv⟩ := (block l hl).2 ⟨j, hj⟩
    exact ⟨c, hc, fun a => (he l hl a).trans (hv a)⟩

end Bridge434.Jac
