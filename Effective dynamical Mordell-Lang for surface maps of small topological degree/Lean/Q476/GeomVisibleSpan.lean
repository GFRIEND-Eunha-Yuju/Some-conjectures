import Mathlib

/-!
# Q476. Spanning a finite extension by a multiplicative filtration

Stabilization occurs over the visible field F even when the original
spaces over K keep growing.
-/

namespace Q476.GeomVisibleSpan

section FieldClosure

variable {L E : Type*} [Field L] [Field E] [Algebra L E]

/-- A product bound on generators extends to both spans. -/
theorem mul_mem_of_generators (S T : Set E) (W : Submodule L E)
    (h : ∀ x ∈ S, ∀ y ∈ T, x * y ∈ W) :
    ∀ x ∈ Submodule.span L S, ∀ y ∈ Submodule.span L T, x * y ∈ W := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => rw [mul_zero]; exact W.zero_mem
    | add y z _ _ hy hz => rw [mul_add]; exact W.add_mem hy hz
    | smul a y _ hy => rw [mul_smul_comm]; exact W.smul_mem a hy
  | zero =>
    intro y _
    rw [zero_mul]
    exact W.zero_mem
  | add x z _ _ hx hz =>
    intro y hy
    rw [add_mul]
    exact W.add_mem (hx y hy) (hz y hy)
  | smul a x _ hx =>
    intro y hy
    rw [smul_mul_assoc]
    exact W.smul_mem a (hx y hy)

/-- Multiplication by any nonzero element is a bijection of the subspace. -/
theorem inv_mem_of_mul_closed [FiniteDimensional L E] (W : Submodule L E)
    (hone : (1 : E) ∈ W) (hmul : ∀ x ∈ W, ∀ y ∈ W, x * y ∈ W)
    (x : E) (hx : x ∈ W) : x⁻¹ ∈ W := by
  by_cases hzero : x = 0
  · rw [hzero, inv_zero]
    exact W.zero_mem
  let multiply : W →ₗ[L] W :=
    { toFun := fun y => ⟨x * y.val, hmul x hx y.val y.property⟩
      map_add' := fun y z => Subtype.ext (mul_add x y.val z.val)
      map_smul' := by
        intro a y
        apply Subtype.ext
        change x * (a • y.val) = a • (x * y.val)
        rw [mul_smul_comm] }
  have hinj : Function.Injective multiply := by
    intro y z h
    apply Subtype.ext
    exact mul_left_cancel₀ hzero (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨1, hone⟩
  have hxy : x * y.val = 1 := congrArg Subtype.val hy
  have heq : x⁻¹ = y.val := by
    calc
      x⁻¹ = x⁻¹ * (x * y.val) := by rw [hxy, mul_one]
      _ = y.val := by rw [← mul_assoc, inv_mul_cancel₀ hzero, one_mul]
  rw [heq]
  exact y.property

end FieldClosure

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Once the F-spans stabilize, the stable space is a field containing the
whole filtration. The generation hypothesis then forces it to equal E. -/
theorem eventually_span_eq_top (F : IntermediateField K E) [FiniteDimensional F E]
    (U : ℕ → Submodule K E) (hmono : Monotone U)
    (hmul : ∀ n m, ∀ x ∈ U n, ∀ y ∈ U m, x * y ∈ U (n + m))
    (hone : (1 : E) ∈ U 0)
    (hgen : IntermediateField.adjoin F (⋃ n, (U n : Set E)) = ⊤) :
    ∃ N, ∀ n ≥ N, Submodule.span F (U n : Set E) = ⊤ := by
  let W : ℕ →o Submodule F E :=
    { toFun := fun n => Submodule.span F (U n : Set E)
      monotone' := fun _ _ h => Submodule.span_mono (hmono h) }
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance W
  have hsub (n : ℕ) (x : E) (hx : x ∈ U n) : x ∈ W N := by
    rw [hN (N + n) (Nat.le_add_right N n)]
    exact Submodule.subset_span (hmono (Nat.le_add_left n N) hx)
  have h1 : (1 : E) ∈ W N := hsub 0 1 hone
  have hclosed : ∀ x ∈ W N, ∀ y ∈ W N, x * y ∈ W N := by
    apply mul_mem_of_generators (U N : Set E) (U N : Set E) (W N)
    exact fun x hx y hy => hsub _ _ (hmul N N x hx y hy)
  let L : IntermediateField F E :=
    { carrier := (W N : Set E)
      zero_mem' := (W N).zero_mem
      one_mem' := h1
      add_mem' := by
        intro x y hx hy
        exact (W N).add_mem hx hy
      mul_mem' := by
        intro x y hx hy
        exact hclosed x hx y hy
      algebraMap_mem' := by
        intro a
        change algebraMap F E a ∈ W N
        simpa only [Algebra.smul_def, mul_one] using (W N).smul_mem a h1
      inv_mem' := by
        intro x hx
        exact inv_mem_of_mul_closed (W N) h1 hclosed x hx }
  have hle : IntermediateField.adjoin F (⋃ n, (U n : Set E)) ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    exact hsub n x hn
  rw [hgen] at hle
  refine ⟨N, fun n hn => ?_⟩
  change W n = ⊤
  rw [← hN n hn]
  apply top_unique
  intro x _
  exact hle (show x ∈ (⊤ : IntermediateField F E) by simp)

end Q476.GeomVisibleSpan
