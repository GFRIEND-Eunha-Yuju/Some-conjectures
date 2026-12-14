import Mathlib.Logic.Equiv.Basic

/-!
In the matching step of Q472, minimal zero subsums give coverage in both
directions. Injectivity of the two lists of values is a separate input.
The equivalence below witnesses the pairing, including for empty index types.
-/

namespace Q472.Pairing.Bijection

theorem exists_equiv {I J V : Type*} (L : I → V) (R : J → V)
    (hl : Function.Injective L) (hr : Function.Injective R)
    (pl : ∀ i, ∃ j, L i = R j) (pr : ∀ j, ∃ i, L i = R j) :
    ∃ e : I ≃ J, ∀ i, L i = R (e i) := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice pl
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice pr
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun i => hl ((hg (f i)).trans (hf i).symm)
    right_inv := fun j => hr ((hf (g j)).symm.trans (hg j))
  }, hf⟩

theorem equiv_unique {I J V : Type*} (L : I → V) (R : J → V)
    (hr : Function.Injective R) {e e' : I ≃ J}
    (he : ∀ i, L i = R (e i)) (he' : ∀ i, L i = R (e' i)) :
    e = e' := by
  apply Equiv.ext
  intro i
  exact hr ((he i).symm.trans (he' i))

end Q472.Pairing.Bijection
