import Q478.EffectiveLoop
import Q478.Forms
import Q478.DescGalois

namespace Q478
open TopologicalSpace Forms

/-- The finite terminal data. The classifier and the local criterion
are supplied by the arithmetic geometry of the particular presentation. -/
structure Terminal (B : Type) (eligible : B → Prop) where
  A : Type
  V : Type
  G : Type
  F : A → Type
  W : ∀ a, F a → Type
  placesDec : DecidableEq V
  R : A → A → Prop
  dec : DecidableRel R
  equiv : Equivalence R
  xs : List A
  descend : A → B
  atlas : ∀ a, PlaceData V (F a) (W a) G
  S : List V
  chosen : ∀ a, F a
  split : ∀ y, eligible y → ∃ a ∈ xs, descend a = y
  invariant : ∀ a b, R a b → descend a = descend b
  reflect : ∀ a b, descend a = descend b → R a b
  extend : ∀ a ∈ xs, eligible (descend a) ↔ (atlas a).localCriterion S

variable {B : Type} {eligible : B → Prop}

def Terminal.output (d : Terminal B eligible) : List B :=
  letI := d.placesDec
  letI := d.dec
  integralForms d.R d.xs d.descend d.atlas d.S d.chosen

theorem Terminal.exact_output (d : Terminal B eligible) :
    d.output.Nodup ∧ ∀ y, y ∈ d.output ↔ eligible y := by
  letI := d.placesDec
  letI := d.dec
  exact ⟨integralForms_nodup d.R d.xs d.descend d.atlas d.S d.chosen d.reflect,
    mem_integralForms_iff d.R d.equiv d.xs d.descend d.atlas d.S d.chosen
      eligible d.split d.invariant d.extend⟩

/-- A single machine works for every interpretation of its input codes.
The checker must still be implemented on algebraic presentations. -/
theorem enumerate_from_checker {S : Type} [Primcodable S] [Primcodable B]
    (check : S → ℕ → Option (List B ⊕ S)) (hc : Computable₂ check) :
    ∃ f : S → Part (List B), Partrec f ∧
      ∀ (X : Type) [TopologicalSpace X] [NoetherianSpace X]
        (G : Type) [Group G] [MulAction G X]
        (cont : ∀ g : G, Continuous (fun x : X => g • x))
        (target : Set X) (eligible : B → Prop)
        (rep : S → Closeds X → Prop),
        (∀ s Z, rep s Z → target ⊆ Z → ∃ n r, check s n = some r) →
        (∀ s Z n a, rep s Z → target ⊆ Z → check s n = some (.inl a) →
          ∃ d : Terminal B eligible, a = d.output) →
        (∀ s Z n t, rep s Z → target ⊆ Z → check s n = some (.inr t) →
          ∃ U : Set X, IsOpen U ∧ ((Z : Set X) ∩ U).Nonempty ∧ Disjoint U target ∧
          ∀ W : Closeds X, (W : Set X) = (Z : Set X) \ Desc.conjugateOpen G U → rep t W) →
        (∀ g : G, ∀ x ∈ target, g • x ∈ target) →
        ∀ s, rep s ⊤ → ∃ a ∈ f s, a.Nodup ∧ ∀ y, y ∈ a ↔ eligible y := by
  let step := fun s => Nat.rfindOpt (check s)
  refine ⟨PFun.fix step, Partrec.fix (Partrec.rfindOpt hc), ?_⟩
  intro X top noeth G grp act cont target eligible rep found last remove stable
  have aux : ∀ Z : Closeds X, ∀ s, rep s Z → target ⊆ Z →
      ∃ a ∈ PFun.fix step s, a.Nodup ∧ ∀ y, y ∈ a ↔ eligible y := by
    intro Z
    apply wellFounded_lt.induction Z
    intro D ih s hs ht
    have hd : (step s).Dom := Nat.rfindOpt_dom.mpr (found s D hs ht)
    obtain ⟨r, hr⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hr
    cases r with
    | inl a =>
      obtain ⟨d, rfl⟩ := last s D n a hs ht hn
      exact ⟨_, PFun.fix_stop hr, d.exact_output⟩
    | inr t =>
      obtain ⟨U, hu, he, hdj, hrep⟩ := remove s D n t hs ht hn
      obtain ⟨closed, strict, keep⟩ :=
        Desc.removeConjugateOpen G cont D.isClosed hu he ht stable hdj
      rw [PFun.fix_fwd_eq hr]
      exact ih ⟨_, closed⟩ strict t (hrep _ rfl) keep
  exact fun s hs => aux ⊤ s hs (Set.subset_univ _)

end Q478

