import Q474.Geometry.ColumnHeight

open scoped Classical
namespace Q474.Geometry
variable {F E ι R S V W : Type} [Field F] [Field E] {κ : ι → Type} [Fintype ι]

theorem columnTest.reflect (σ : F →+* E) {l : ℕ}
    {r : R → F} {s : S → F} {v : V → F} {w : W → F} {t : ∀ i, κ i → F}
    (h : columnTest l (σ ∘ r) (σ ∘ s) (σ ∘ v) (σ ∘ w) (fun i => σ ∘ t i)) :
    columnTest l r s v w t := by
  obtain ⟨c,hc,he⟩ := h
  simp only [Function.comp_apply,← map_pow,← map_prod,← map_mul] at he
  by_cases hz : ∀ k b (a : ∀ i, κ i), s k ^ l * w b * ∏ i, t i (a i) = 0
  · refine ⟨1,one_ne_zero,fun k b a => ?_⟩
    obtain ⟨i,j,hij⟩ := he k b a
    refine ⟨i,j,σ.injective ?_⟩
    rw [hij,hz k b a,mul_zero,map_zero,mul_zero]
  push Not at hz
  obtain ⟨k,b,a,hn⟩ := hz
  obtain ⟨i,j,hij⟩ := he k b a
  have eq : σ ((r i ^ l * v j) / (s k ^ l * w b * ∏ h, t h (a h))) = c := by
    rw [map_div₀,hij,mul_div_cancel_right₀ _ ((map_ne_zero_iff σ σ.injective).mpr hn)]
  refine ⟨(r i ^ l * v j) / (s k ^ l * w b * ∏ h, t h (a h)),fun e => hc (eq.symm.trans (by rw [e,map_zero])),?_⟩
  intro k' b' a'
  obtain ⟨u,m,hum⟩ := he k' b' a'
  refine ⟨u,m,σ.injective ?_⟩
  rw [hum,map_mul σ (_ / _),eq]

end Q474.Geometry
