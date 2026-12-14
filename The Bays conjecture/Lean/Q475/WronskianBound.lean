import Q475.WronskianCircuit

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} [Fintype ι]

/-- A bound from the distinguished vertex of every circuit gives a uniform
bound throughout a minimal vanishing block. -/
theorem circuit_bound (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hzero : ∑ i, x i = 0)
    (hmin : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (v : ι → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hc : ∀ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e → (∀ i, c i ≠ 0) → (∑ i, c i • x (e i)) = 0 →
      LinearIndependent K (fun i : Fin n => x (e i.succ)) →
        ∀ j : Fin n, |v (e j.succ) - v (e 0)| ≤ B) :
    ∀ i j, |v i - v j| ≤ 2 * (Fintype.card ι : ℤ) * (B+1) := by
  classical
  -- An empty interval would split every circuit along the same cut.
  have hit (i j : ι) (t : ℤ) (hi : v i ≤ t) (hj : t < v j) :
      ∃ u, t < v u ∧ v u ≤ t + 2 * (B+1) := by
    by_contra hmiss
    let R : ι → ι → Prop := fun a b => v a ≤ t ↔ v b ≤ t
    have hR : Equivalence R :=
      ⟨fun _ => Iff.rfl, fun h => Iff.symm h, fun h k => Iff.trans h k⟩
    have allR : ∀ a b, R a b := by
      apply circuit_connected (K := K) x hx hzero hmin R hR
      intro n e c he hne heq hli
      have dist (a : Fin (n+1)) : |v (e a) - v (e 0)| ≤ B := by
        refine Fin.cases ?_ (hc n e c he hne heq hli) a
        simpa using hB
      have side (a b : Fin (n+1)) (ha : v (e a) ≤ t) : v (e b) ≤ t := by
        by_contra! hb
        refine hmiss ⟨e b, hb, ?_⟩
        have ha' := abs_le.mp (dist a)
        have hb' := abs_le.mp (dist b)
        omega
      exact fun a b => ⟨side a b, side b a⟩
    exact (not_le.mpr hj) ((allR i j).mp hi)
  -- Too large a difference would supply more disjoint intervals than indices.
  have upper (i j : ι) : v j - v i ≤ 2 * (Fintype.card ι : ℤ) * (B+1) := by
    by_contra! h
    let w := 2 * (B+1)
    have hw : 0 ≤ w := by dsimp [w]; omega
    have gap : (Fintype.card ι : ℤ) * w < v j - v i := by
      rwa [mul_assoc, mul_left_comm] at h
    let t (k : Fin (Fintype.card ι + 1)) := v i + (k.val : ℤ) * w
    have hinterval (k : Fin (Fintype.card ι + 1)) :
        ∃ u, t k < v u ∧ v u ≤ t k + w := by
      apply hit i j (t k)
      · exact le_add_of_nonneg_right (mul_nonneg (by omega) hw)
      · have hk := mul_le_mul_of_nonneg_right
          (show (k.val : ℤ) ≤ Fintype.card ι by omega) hw
        dsimp [t]
        omega
    choose f hf using hinterval
    have sep (a b : Fin (Fintype.card ι + 1)) (hab : a < b) : f a ≠ f b := by
      have hg := mul_le_mul_of_nonneg_right
        (show (a.val : ℤ) + 1 ≤ b.val by omega) hw
      rw [add_mul, one_mul] at hg
      have ha := (hf a).2
      have hb := (hf b).1
      intro he
      rw [he] at ha
      dsimp [t] at ha hb
      omega
    have hinj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | he | hgt
      · exact (sep a b hlt hab).elim
      · exact he
      · exact (sep b a hgt hab.symm).elim
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hcard
    omega
  intro i j
  have h₁ := upper i j
  have h₂ := upper j i
  exact abs_le.mpr ⟨by omega, h₂⟩

end Q475
