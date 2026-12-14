import Q476.CurveModels

/-! Restrict a model to any computable forward invariant point family. -/

namespace Q476.CurveRestrict

open Q476.CurveModels

variable {A Y : Type*} (e : A ↪ Y)
  {u : A → A} {v : Y → Y} {hit : A → Bool} {test : Y → Bool}

theorem restrictHeight (x : ℕ → A) (y : ℕ → Y) (above : ℕ → Bool)
    (compatible : ∀ z, hit z = test (e z)) (orbit : ∀ n, e (x n) = y n)
    (evidence : HeightEvidence y test above) : HeightEvidence x hit above := by
  obtain ⟨h, C, T, small, bounded, compareHeight, threshold, step⟩ := evidence
  refine ⟨fun z => h (e z), C, T, fun B => (small B).preimage_embedding e,
    ?_, ?_, threshold, ?_⟩
  · intro n
    simpa only [compatible, orbit] using bounded n
  · intro n
    simpa only [orbit] using compareHeight n
  · simpa only [orbit] using step

theorem restrictFinite (semi : Function.Semiconj e u v) (family : Set (Y → Y))
    (finite : family.Finite) (one : id ∈ family) (closed : ∀ f ∈ family, f ∘ v ∈ family) :
    (Set.range (fun n : ℕ => u^[n])).Finite := by
  have powers : ∀ n : ℕ, v^[n] ∈ family := by
    intro n
    induction n with
    | zero => exact one
    | succ n ih => exact closed _ ih
  let post := fun f : A → A => e ∘ f
  have inj : Function.Injective post := by
    intro f g eq
    funext z
    exact e.injective (congrFun eq z)
  apply ((finite.image (fun f => f ∘ e)).preimage inj.injOn).subset
  rintro _ ⟨n, rfl⟩
  exact ⟨v^[n], powers n, funext (fun z => (semi.iterate_right n z).symm)⟩

def model (Q : A) (semi : Function.Semiconj e u v)
    (compatible : ∀ z, hit z = test (e z)) (source : Model v (e Q) test) :
    Model u Q hit := by
  cases source with
  | fixed same => exact .fixed (e.injective ((semi Q).trans same))
  | finite family small one closed =>
    refine .finite (Set.range (fun n : ℕ => u^[n]))
      (restrictFinite e semi family small one closed) ⟨0, rfl⟩ ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨n + 1, rfl⟩
  | height above evidence =>
    exact .height above (restrictHeight e _ _ above compatible
      (fun n => semi.iterate_right n Q) evidence)
  | elliptic above evidence =>
    exact .elliptic above (fun r hr => restrictHeight e _ _ _ compatible
      (fun n => semi.iterate_right (12 * n + r) Q) (evidence r hr))
  | line coordinate targets atZero shift members =>
    refine .line (fun z => coordinate (e z)) targets atZero ?_ ?_
    · intro n
      rw [semi, semi.iterate_right n Q]
      exact shift n
    · intro n h
      rw [compatible, semi.iterate_right n Q] at h
      rw [semi.iterate_right n Q]
      exact members n h

end Q476.CurveRestrict
