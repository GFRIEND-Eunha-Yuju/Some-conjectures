import Q476.CurveEvaluation

/-! Pullback on a generated function field. Finite fibers preserve cofinite
identities under composition. The extension from the coordinate functions
is unique because a nonzero field element has eventually nonzero values. -/

namespace Q476.CurveEvaluation

open Filter

variable {K F X : Type*} [Field K] [Field F] [Algebra K F] {d : ℕ}

theorem unique [Infinite X] (E : CurveGenericValues.Evaluation K F X)
    {s t : F} (same : ∀ᶠ x in cofinite, E.value s x = E.value t x) : s = t := by
  by_contra ne
  obtain ⟨x, hx, add, nonzero⟩ :=
    (same.and ((E.add (s - t) t).and (E.eventually_ne_zero (sub_ne_zero.mpr ne)))).exists
  rw [sub_add_cancel, hx] at add
  exact nonzero (add_right_cancel (add.symm.trans (zero_add _).symm))

private theorem represented (E : CurveGenericValues.Evaluation K F X)
    (g : X → X) (tends : Tendsto g cofinite cofinite)
    (a : Fin d → F) (gen : IntermediateField.adjoin K (Set.range a) = ⊤)
    (b : Fin d → F) (along : ∀ i, ∀ᶠ x in cofinite, E.value (a i) (g x) = E.value (b i) x)
    (t : F) : ∃ s : F, ∀ᶠ x in cofinite, E.value t (g x) = E.value s x := by
  have mem : t ∈ IntermediateField.adjoin K (Set.range a) := by rw [gen]; trivial
  refine IntermediateField.adjoin_induction K (motive := fun v _ =>
    ∃ s : F, ∀ᶠ x in cofinite, E.value v (g x) = E.value s x) ?_ ?_ ?_ ?_ ?_ mem
  · rintro _ ⟨i, rfl⟩
    exact ⟨b i, along i⟩
  · intro c
    refine ⟨algebraMap K F c, ?_⟩
    filter_upwards [tends.eventually (E.const c), E.const c] with x h k
    exact h.trans k.symm
  · rintro s t _ _ ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p + q, ?_⟩
    filter_upwards [tends.eventually (E.add s t), E.add p q, hp, hq] with x h k ep eq
    rw [h, k, ep, eq]
  · rintro s _ ⟨p, hp⟩
    refine ⟨p⁻¹, ?_⟩
    filter_upwards [tends.eventually (E.eventually_inv s), E.eventually_inv p, hp] with x h k ep
    rw [h, k, ep]
  · rintro s t _ _ ⟨p, hp⟩ ⟨q, hq⟩
    refine ⟨p * q, ?_⟩
    filter_upwards [tends.eventually (E.mul s t), E.mul p q, hp, hq] with x h k ep eq
    rw [h, k, ep, eq]

theorem exists_pullback [Infinite X] (E : CurveGenericValues.Evaluation K F X)
    (g : X → X) (fibers : ∀ y, Set.Finite {x | g x = y})
    (a : Fin d → F) (w : X → Fin d → K)
    (gen : IntermediateField.adjoin K (Set.range a) = ⊤)
    (coords : ∀ i, ∀ᶠ x in cofinite, w x i = E.value (a i) x)
    (b : Fin d → F) (along : ∀ i, ∀ᶠ x in cofinite, w (g x) i = E.value (b i) x) :
    ∃ σ : F →ₐ[K] F, ∀ t, ∀ᶠ x in cofinite, E.value t (g x) = E.value (σ t) x := by
  have tends : Tendsto g cofinite cofinite := Tendsto.cofinite_of_finite_preimage_singleton fibers
  have lift (i : Fin d) : ∀ᶠ x in cofinite, E.value (a i) (g x) = E.value (b i) x := by
    filter_upwards [tends.eventually (coords i), along i] with x h k
    exact h.symm.trans k
  choose σ pull using represented E g tends a gen b lift
  have constants (c : K) : σ (algebraMap K F c) = algebraMap K F c := by
    apply unique E
    filter_upwards [pull (algebraMap K F c), tends.eventually (E.const c), E.const c] with x h k e
    exact h.symm.trans (k.trans e.symm)
  have add (s t : F) : σ (s + t) = σ s + σ t := by
    apply unique E
    filter_upwards [pull (s+t), tends.eventually (E.add s t), pull s, pull t,
      E.add (σ s) (σ t)] with x h k hs ht e
    rw [← h, k, e, hs, ht]
  have mul (s t : F) : σ (s * t) = σ s * σ t := by
    apply unique E
    filter_upwards [pull (s*t), tends.eventually (E.mul s t), pull s, pull t,
      E.mul (σ s) (σ t)] with x h k hs ht e
    rw [← h, k, e, hs, ht]
  exact ⟨{ toFun := σ
           map_one' := by simpa only [map_one] using constants 1
           map_mul' := mul
           map_zero' := by simpa only [map_zero] using constants 0
           map_add' := add
           commutes' := constants }, pull⟩

end Q476.CurveEvaluation
