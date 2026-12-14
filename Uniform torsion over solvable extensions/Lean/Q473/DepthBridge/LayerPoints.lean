import Q473.PrimeBridge.Tower

/-! Realization of residue coordinates as geometric torsion points at all
levels, including level zero, and on powers of the original group. -/

namespace Q473.DepthBridge

open Q473.PrimeBridge

variable {p : ℕ} {N X : Type} [AddCommGroup X]

/-- Invert the chosen coordinates on a positive layer and use the zero
map on the trivial layer. -/
noncomputable def layerPoint (E : LayerCoordinates p N X) (a : ℕ) :
    (N → ZMod (p ^ a)) →+ X :=
  if ha : 0 < a then
    (killedBy X p a).subtype.comp (E.coord a ha).symm.toAddMonoidHom
  else 0

theorem layerPoint_pos (E : LayerCoordinates p N X) (a : ℕ) (ha : 0 < a)
    (x : N → ZMod (p ^ a)) :
    layerPoint E a x = ((E.coord a ha).symm x).val := by
  rw [layerPoint, dif_pos ha]
  rfl

theorem layerPoint_injective (E : LayerCoordinates p N X) (a : ℕ) :
    Function.Injective (layerPoint E a) := by
  by_cases ha : 0 < a
  · intro x y h
    rw [layerPoint_pos E a ha, layerPoint_pos E a ha] at h
    exact (E.coord a ha).symm.injective (Subtype.ext h)
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    subst a
    let : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact fun _ _ _ => Subsingleton.elim _ _

theorem layerPoint_killed (E : LayerCoordinates p N X) (a : ℕ)
    (x : N → ZMod (p ^ a)) : (p ^ a) • layerPoint E a x = 0 := by
  by_cases ha : 0 < a
  · rw [layerPoint_pos E a ha]
    exact ((E.coord a ha).symm x).property
  · simp [layerPoint, ha]

theorem layerPoint_onto (E : LayerCoordinates p N X) (a : ℕ) (x : X)
    (h : (p ^ a) • x = 0) : ∃ u, layerPoint E a u = x := by
  by_cases ha : 0 < a
  · refine ⟨E.coord a ha ⟨x, h⟩, ?_⟩
    rw [layerPoint_pos E a ha, AddEquiv.symm_apply_apply]
  · have ha0 : a = 0 := Nat.eq_zero_of_not_pos ha
    subst a
    rw [pow_zero, one_smul] at h
    exact ⟨0, (map_zero (layerPoint E 0)).trans h.symm⟩

theorem layerPoint_compatible (E : LayerCoordinates p N X) (m n : ℕ) (hmn : m ≤ n)
    (x : N → ZMod (p ^ n)) :
    (p ^ (n - m)) • layerPoint E n x =
      layerPoint E m (fun i => ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (x i)) := by
  by_cases hm : 0 < m
  · have hn := lt_of_lt_of_le hm hmn
    have hk : (p ^ m) • ((p ^ (n - m)) • layerPoint E n x) = 0 := by
      rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hmn, layerPoint_killed]
    let y : killedBy X p m := ⟨(p ^ (n - m)) • layerPoint E n x, hk⟩
    have he := E.compatible m n hm hmn ((E.coord n hn).symm x) y
      (by rw [← layerPoint_pos E n hn])
    have heq : (fun i => ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (x i)) =
        E.coord m hm y := by
      funext i
      simpa only [AddEquiv.apply_symm_apply] using he i
    rw [heq, layerPoint_pos E m hm, AddEquiv.symm_apply_apply]
  · have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    rw [Nat.sub_zero, layerPoint_killed]
    rw [layerPoint, dif_neg (Nat.lt_irrefl 0)] <;> rfl

variable {I : Type}

/-- Apply the point coordinates separately to each copy of the group. -/
noncomputable def powerPoint (E : LayerCoordinates p N X) (a : ℕ) :
    (I × N → ZMod (p ^ a)) →+ (I → X) where
  toFun x i := layerPoint E a (fun j => x (i, j))
  map_zero' := funext fun _ => map_zero (layerPoint E a)
  map_add' x y := funext fun i =>
    map_add (layerPoint E a) (fun j => x (i, j)) (fun j => y (i, j))

theorem powerPoint_apply (E : LayerCoordinates p N X) (a : ℕ)
    (x : I × N → ZMod (p ^ a)) (i : I) :
    powerPoint E a x i = layerPoint E a (fun j => x (i, j)) := rfl

theorem powerPoint_injective (E : LayerCoordinates p N X) (a : ℕ) :
    Function.Injective (powerPoint (I := I) E a) := by
  intro x y h
  funext j
  have hi : (fun b => x (j.1, b)) = (fun b => y (j.1, b)) :=
    layerPoint_injective E a (congrFun h j.1)
  exact congrFun hi j.2

theorem powerPoint_killed (E : LayerCoordinates p N X) (a : ℕ)
    (x : I × N → ZMod (p ^ a)) : (p ^ a) • powerPoint E a x = 0 :=
  funext fun i => layerPoint_killed E a (fun j => x (i, j))

theorem powerPoint_onto (E : LayerCoordinates p N X) (a : ℕ) (x : I → X)
    (h : (p ^ a) • x = 0) : ∃ u, powerPoint E a u = x := by
  choose u hu using fun i => layerPoint_onto E a (x i) (congrFun h i)
  exact ⟨fun j => u j.1 j.2, funext hu⟩

theorem powerPoint_compatible (E : LayerCoordinates p N X) (m n : ℕ) (hmn : m ≤ n)
    (x : I × N → ZMod (p ^ n)) :
    (p ^ (n - m)) • powerPoint E n x =
      powerPoint E m (fun i => ZMod.castHom (pow_dvd_pow p hmn) (ZMod (p ^ m)) (x i)) :=
  funext fun i => layerPoint_compatible E m n hmn (fun j => x (i, j))

end Q473.DepthBridge
