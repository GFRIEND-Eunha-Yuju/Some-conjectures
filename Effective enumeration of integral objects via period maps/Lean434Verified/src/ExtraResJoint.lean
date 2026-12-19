import Q478.ResClosure

open Set

namespace Q478.Res

/-- Pointwise gluing on the atlas and compatibility along arrows.  Each
section is given only on its own open.  The closed diagonal on overlaps
and on arrows is expressed by closed equalizers.  Existence of the local
extensions and effective descent for the geometric objects are external. -/
theorem glue_integral_sections {X R I : Type*}
    [TopologicalSpace X] [TopologicalSpace R]
    (F : X → Type*) (U : I → Set X)
    (cover : ∀ x, ∃ i, x ∈ U i)
    (s : ∀ i x, x ∈ U i → F x)
    (D : Set X) (hd : Dense D) (generic : ∀ x, x ∈ D → F x)
    (extendsOn : ∀ i x h hx, s i x h = generic x hx)
    (sep : ∀ i j, IsOpen {x | ∃ hi : x ∈ U i, ∃ hj : x ∈ U j,
      s i x hi ≠ s j x hj})
    (p q : R → X) (hp : Continuous p) (hop : IsOpenMap p)
    (stable : ∀ r, p r ∈ D → q r ∈ D)
    (transfer : ∀ r, F (p r) → F (q r))
    (compatible : ∀ r h, transfer r (generic (p r) h) =
      generic (q r) (stable r h))
    (arrowSep : ∀ i j, IsOpen {r | ∃ hi : p r ∈ U i, ∃ hj : q r ∈ U j,
      transfer r (s i (p r) hi) ≠ s j (q r) hj}) :
    ∃! t : (∀ x, F x), (∀ i x h, t x = s i x h) ∧
      (∀ x h, t x = generic x h) ∧ (∀ r, transfer r (t (p r)) = t (q r)) := by
  let idx := fun x => Classical.choose (cover x)
  have mem : ∀ x, x ∈ U (idx x) := fun x => Classical.choose_spec (cover x)
  let t : ∀ x, F x := fun x => s (idx x) x (mem x)
  have agree : ∀ i x h, t x = s i x h := by
    intro i x h
    by_contra hne
    obtain ⟨y, ⟨ha, hb, bad⟩, hy⟩ :=
      (mem_closure_iff.mp (hd x)) _ (sep (idx x) i) ⟨mem x, h, hne⟩
    exact bad ((extendsOn (idx x) y ha hy).trans (extendsOn i y hb hy).symm)
  have d : Dense (p ⁻¹' D) := by
    intro r
    rw [← pullback_closure hp hop]
    exact hd (p r)
  refine ⟨t, ⟨agree, fun x h => extendsOn (idx x) x (mem x) h, ?_⟩, ?_⟩
  · intro r
    by_contra hne
    obtain ⟨a, ⟨ha, hb, bad⟩, h⟩ :=
      (mem_closure_iff.mp (d r)) _ (arrowSep (idx (p r)) (idx (q r)))
        ⟨mem (p r), mem (q r), hne⟩
    exact bad ((congrArg (transfer a) (extendsOn (idx (p r)) (p a) ha h)).trans
      ((compatible a h).trans (extendsOn (idx (q r)) (q a) hb (stable a h)).symm))
  · intro k hk
    funext x
    exact hk.1 (idx x) x (mem x)

end Q478.Res


