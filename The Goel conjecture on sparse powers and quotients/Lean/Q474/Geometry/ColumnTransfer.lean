import Q474.Geometry.ColumnHeight

open scoped Classical
namespace Q474.Geometry
variable {F ι R S V W : Type} [Field F] {κ : ι → Type} [Fintype ι]
    {l : ℕ} {r : R → F} {s : S → F} {v : V → F} {w : W → F}
    {t : ∀ i, κ i → F}

theorem columnTest.transfer {A B C D : Type}
    (h : columnTest l r s v w t)
    (e : A ≃ R) (f : B ≃ S) (g : C ≃ V) (d : D ≃ W)
    {r' : A → F} {s' : B → F} {v' : C → F} {w' : D → F}
    (a b c u : Fˣ) (hr : ∀ i, r' i = a.val * r (e i))
    (hs : ∀ i, s' i = b.val * s (f i)) (hv : ∀ i, v' i = c.val * v (g i))
    (hw : ∀ i, w' i = u.val * w (d i)) :
    columnTest l r' s' v' w' t := by
  obtain ⟨z,hz,he⟩ := h
  refine ⟨(a.val ^ l * c.val * z) / (b.val ^ l * u.val),by exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ a.ne_zero) c.ne_zero) hz) (mul_ne_zero (pow_ne_zero _ b.ne_zero) u.ne_zero),?_⟩
  intro k j p
  obtain ⟨i,m,hm⟩ := he (f k) (d j) p
  refine ⟨e.symm i,g.symm m,?_⟩
  rw [hr,hs,hv,hw,e.apply_symm_apply,g.apply_symm_apply,mul_pow,mul_pow]
  calc
    _ = a.val ^ l * c.val * (r i ^ l * v m) := by ring
    _ = _ := by rw [hm]; field_simp

theorem columnTest.build {τ μ ν : Type} (l : ℕ) (r : R → F) (s : S → F)
    (v : μ → F) (w : ν → F) (z : F) (hz : z ≠ 0) (u : τ → F)
    (pick : (∀ i, κ i) → τ) (c : ι → F) (hc : ∀ i, c i ≠ 0)
    (he : ∀ a, (∏ i, c i) * u (pick a) = ∏ i, t i (a i)) :
    columnTest l r s (fun j : (S × τ) × (μ ⊕ ν) =>
      s j.1.1 ^ l * u j.1.2 * Sum.elim v (fun b => z * w b) j.2)
      (fun j : R × ν => r j.1 ^ l * w j.2) t := by
  have hn : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  refine ⟨z / (∏ i, c i),div_ne_zero hz hn,?_⟩
  rintro k ⟨i,b⟩ a
  refine ⟨i,((k,pick a),Sum.inr b),?_⟩
  simp only [Sum.elim_inr,← he a]
  field_simp
 

end Q474.Geometry
