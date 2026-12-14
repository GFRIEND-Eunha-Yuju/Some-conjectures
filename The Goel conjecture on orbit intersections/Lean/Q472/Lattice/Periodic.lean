import Q472.Lattice.Row

/-!
On the zero locus of the free coordinates, a row's group value is
determined by its two parameter residues modulo the annihilator.
-/

namespace Q472.Lattice

variable {G : Type*} [AddCommGroup G] {s : ℕ} {f : (Fin s → ℤ) →+ G}

theorem periodic (F : Free f) (w : Row s) (x y u v : ℤ)
    (hx : (F.D : ℤ) ∣ x - u) (hy : (F.D : ℤ) ∣ y - v)
    (hxy : F.coord (w.eval x y) = 0) (huv : F.coord (w.eval u v) = 0) :
    f (w.eval x y) = f (w.eval u v) := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  have hdiff : w.eval x y - w.eval u v = F.D • (k • w.a + l • w.b) := by
    calc
      _ = (x - u) • w.a + (y - v) • w.b := by
        rw [sub_smul, sub_smul]
        unfold Row.eval
        abel
      _ = _ := by
        rw [hk, hl, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul, smul_add]
  have hzero : F.D • F.coord (k • w.a + l • w.b) = 0 := by
    rw [← map_nsmul, ← hdiff, map_sub, hxy, huv, sub_zero]
  have hcoord : F.coord (k • w.a + l • w.b) = 0 := by
    funext i
    have hi := congrFun hzero i
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast (Nat.ne_of_gt F.pos))
  apply sub_eq_zero.mp
  rw [← map_sub, hdiff, map_nsmul]
  exact (F.spec _).mp hcoord

end Q472.Lattice
