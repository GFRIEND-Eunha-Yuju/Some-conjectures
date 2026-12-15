import Mathlib

namespace Positive

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

theorem imm_inverse (D : E →L[ℂ] F) :
    ∃ L : F →L[ℂ] E, ∀ x, D (L (D x)) = D x := by
  let R := D.toLinearMap.range
  obtain ⟨i, hi⟩ := LinearMap.exists_rightInverse_of_surjective
    D.toLinearMap.rangeRestrict D.toLinearMap.range_rangeRestrict
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  refine ⟨(i.comp p).toContinuousLinearMap, fun x => ?_⟩
  have hproj : p (R.subtype (D.toLinearMap.rangeRestrict x)) =
      D.toLinearMap.rangeRestrict x := by
    first | exact LinearMap.congr_fun hp _ | exact hp _
  have hsect : D.toLinearMap.rangeRestrict (i (D.toLinearMap.rangeRestrict x)) =
      D.toLinearMap.rangeRestrict x := by
    first | exact LinearMap.congr_fun hi _ | exact hi _
  change D (i (p (R.subtype (D.toLinearMap.rangeRestrict x)))) = D x
  rw [hproj]
  exact congrArg R.subtype hsect

theorem imm_min_kernel (f : E → E →L[ℂ] F) {s : Set E} (hs : s.Nonempty) :
    ∃ a ∈ s, ∀ x ∈ s, Module.finrank ℂ (LinearMap.ker (f a).toLinearMap) ≤
      Module.finrank ℂ (LinearMap.ker (f x).toLinearMap) := by
  classical
  obtain ⟨y, hy⟩ := hs
  have hex : ∃ n : ℕ, ∃ a ∈ s, Module.finrank ℂ (LinearMap.ker (f a).toLinearMap) = n :=
    ⟨_, y, hy, rfl⟩
  obtain ⟨a, ha, he⟩ := Nat.find_spec hex
  refine ⟨a, ha, fun x hx => ?_⟩
  rw [he]
  exact Nat.find_min' hex ⟨x, hx, rfl⟩

theorem imm_kernel (D B : E →L[ℂ] F) (T : E →L[ℂ] E)
    (h : Module.finrank ℂ (LinearMap.ker D.toLinearMap) ≤
      Module.finrank ℂ (LinearMap.ker B.toLinearMap))
    (hk : ∀ v, B (T v) = 0 → D v = 0) : ∀ v, D v = 0 → B (T v) = 0 := by
  let C := B.toLinearMap.comp T.toLinearMap
  have hsub : C.ker ≤ D.toLinearMap.ker := fun v hv => hk v hv
  have hr : C.range ≤ B.toLinearMap.range := by
    rintro _ ⟨v, rfl⟩
    exact ⟨T v, rfl⟩
  have hdim := Submodule.finrank_mono hr
  have hc := C.finrank_range_add_finrank_ker
  have hb := B.toLinearMap.finrank_range_add_finrank_ker
  have heq : C.ker = D.toLinearMap.ker :=
    Submodule.eq_of_le_of_finrank_eq hsub (by
      have := Submodule.finrank_mono hsub
      omega)
  intro v hv
  change v ∈ C.ker
  rw [heq]
  exact hv

end Positive
