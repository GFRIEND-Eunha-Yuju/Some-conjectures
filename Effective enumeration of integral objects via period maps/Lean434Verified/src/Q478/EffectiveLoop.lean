import Mathlib.Computability.Partrec
import Mathlib.Topology.NoetherianSpace

namespace Q478
open TopologicalSpace

/-- A checker may reject arbitrarily many candidates before accepting one.
The state codes are independent of the topological spaces used for termination. -/
theorem effectiveLoop {S A : Type} [Primcodable S] [Primcodable A]
    {X : Type*} [TopologicalSpace X] [NoetherianSpace X]
    (check : S → ℕ → Option (A ⊕ S)) (hc : Computable₂ check)
    (valid : S → Closeds X → Prop) (good : A → Prop)
    (found : ∀ s Z, valid s Z → ∃ n r, check s n = some r)
    (last : ∀ s Z n a, valid s Z → check s n = some (.inl a) → good a)
    (shrink : ∀ s Z n t, valid s Z → check s n = some (.inr t) →
      ∃ W : Closeds X, W < Z ∧ valid t W) :
    ∃ f : S → Part A, Partrec f ∧ ∀ Z s, valid s Z → ∃ a ∈ f s, good a := by
  let step := fun s => Nat.rfindOpt (check s)
  refine ⟨PFun.fix step, Partrec.fix (Partrec.rfindOpt hc), ?_⟩
  intro Z
  have wf : WellFounded ((· < ·) : Closeds X → Closeds X → Prop) := wellFounded_lt
  induction Z using wf.induction with
  | h Z ih =>
    intro s hs
    have hd : (step s).Dom := Nat.rfindOpt_dom.mpr (found s Z hs)
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hr
    cases r with
    | inl a => exact ⟨a, PFun.fix_stop hr, last s Z n a hs hn⟩
    | inr t =>
      obtain ⟨W, hW, ht⟩ := shrink s Z n t hs hn
      rw [PFun.fix_fwd_eq hr]
      exact ih W hW t ht

end Q478

