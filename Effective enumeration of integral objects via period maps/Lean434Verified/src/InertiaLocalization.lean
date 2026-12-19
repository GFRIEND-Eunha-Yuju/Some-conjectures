import InertiaLocal

namespace Bridge434.Inertia

theorem localAlgebra_isLocalization {D F : Type*} [CommRing D] [Field F]
    [Algebra D F] (hinj : Function.Injective (algebraMap D F))
    (p : Ideal D) [p.IsPrime] :
    IsLocalization p.primeCompl (localAlgebra (F := F) D p) := by
  rw [isLocalization_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro s
    have hs : algebraMap D F s.val ≠ 0 := by
      intro h
      have he := hinj (h.trans (map_zero (algebraMap D F)).symm)
      exact s.property (he.symm ▸ p.zero_mem)
    let b : localAlgebra (F := F) D p :=
      ⟨(algebraMap D F s.val)⁻¹, s.val, s.property, 1, by rw [map_one, mul_inv_cancel₀ hs]⟩
    have hb : algebraMap D (localAlgebra (F := F) D p) s.val * b = 1 :=
      Subtype.ext (mul_inv_cancel₀ hs)
    exact ⟨⟨_, b, hb, (mul_comm _ _).trans hb⟩, rfl⟩
  · intro z
    obtain ⟨s, hs, a, ha⟩ := z.property
    exact ⟨(a, ⟨s, hs⟩), Subtype.ext ((mul_comm _ _).trans ha)⟩
  · intro x y h
    have he : x = y := hinj (congrArg Subtype.val h)
    exact ⟨1, by rw [he]⟩

#print axioms localAlgebra_isLocalization
end Bridge434.Inertia
