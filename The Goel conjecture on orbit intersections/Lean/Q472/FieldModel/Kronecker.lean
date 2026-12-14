import Q472.FieldModel.Gauss

/-!
Finite irreducibility test for a positive-degree monic integer polynomial.
Mignotte's bound gives a box of integer coefficient vectors. Testing pairs
of vectors uses only equality, multiplication, degrees and leading terms.
The Mahler measure occurs only in the proof of the natural-number bound.
-/

namespace Q472.FieldModel.Kronecker

open Polynomial

def bound (n s : ℕ) : ℕ := 2 ^ n * s

/-- Input consists of the degree and the sum of absolute coefficients. -/
def codes (n s : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ : Fin n =>
    Finset.Icc (-(bound n s : ℤ)) (bound n s : ℤ)

private theorem cast_norm (z : ℤ) :
    ‖(Int.castRingHom ℂ) z‖ = (z.natAbs : ℝ) := by
  change ‖(z : ℂ)‖ = (z.natAbs : ℝ)
  rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private theorem one_le_measure (r : Polynomial ℤ) (hr : r ≠ 0) :
    1 ≤ (r.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have hz : r.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hr
  have hcast : (Int.castRingHom ℂ) r.leadingCoeff ≠ 0 := by
    change (r.leadingCoeff : ℂ) ≠ 0
    exact_mod_cast hz
  apply Polynomial.one_le_mahlerMeasure_of_one_le_norm_leadingCoeff
  rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hcast, cast_norm]
  have h : 1 ≤ r.leadingCoeff.natAbs := Int.natAbs_pos.mpr hz
  exact_mod_cast h

private theorem measure_bound (p : Polynomial ℤ) :
    (p.map (Int.castRingHom ℂ)).mahlerMeasure ≤
      ((∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs : ℕ) : ℝ) := by
  apply (Polynomial.mahlerMeasure_le_sum_norm_coeff _).trans
  have hdeg : (p.map (Int.castRingHom ℂ)).natDegree < p.natDegree + 1 :=
    Nat.lt_succ_of_le Polynomial.natDegree_map_le
  rw [(p.map (Int.castRingHom ℂ)).sum_over_range'
      (f := fun _ z => ‖z‖) (fun _ => by simp) _ hdeg,
    Nat.cast_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => by
    rw [Polynomial.coeff_map, cast_norm])

theorem coeff_bound (p q : Polynomial ℤ) (hp : p.Monic) (hd : q ∣ p) (i : ℕ) :
    (q.coeff i).natAbs ≤ bound p.natDegree
      (∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs) := by
  obtain ⟨r, hqr⟩ := hd
  have hne : q * r ≠ 0 := hqr ▸ hp.ne_zero
  obtain ⟨hq, hr⟩ := mul_ne_zero_iff.mp hne
  have hdeg : q.natDegree ≤ p.natDegree := by
    rw [hqr, Polynomial.natDegree_mul hq hr]
    exact Nat.le_add_right _ _
  have hchoose : (q.map (Int.castRingHom ℂ)).natDegree.choose i ≤ 2 ^ p.natDegree :=
    (Nat.choose_le_two_pow _ _).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (Polynomial.natDegree_map_le.trans hdeg))
  have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure i
    (q.map (Int.castRingHom ℂ)) (r.map (Int.castRingHom ℂ)) (one_le_measure r hr)
  rw [Polynomial.coeff_map, cast_norm, ← Polynomial.map_mul, ← hqr] at h
  unfold bound
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul]
  exact h.trans (mul_le_mul (Nat.cast_le.mpr hchoose) (measure_bound p)
    (Polynomial.mahlerMeasure_nonneg _) (Nat.cast_nonneg _))

/-- Polynomial interpretation of the finite coefficient box. -/
noncomputable def candidates (p : Polynomial ℤ) : Finset (Polynomial ℤ) :=
  (codes p.natDegree
    (∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i).natAbs)).image
      fun c => ∑ i : Fin p.natDegree, Polynomial.monomial i.val (c i)

theorem proper_factor_mem (p q : Polynomial ℤ) (hp : p.Monic) (hd : q ∣ p)
    (_hq : 0 < q.natDegree) (hlt : q.natDegree < p.natDegree) :
    q ∈ candidates p := by
  unfold candidates
  refine Finset.mem_image.mpr ⟨fun i => q.coeff i.val, ?_, ?_⟩
  · apply Fintype.mem_piFinset.mpr
    intro i
    apply Finset.mem_Icc.mpr
    have h := coeff_bound p q hp hd i.val
    exact abs_le.mp (by rw [Int.abs_eq_natAbs]; exact_mod_cast h)
  · exact (Fin.sum_univ_eq_sum_range
      (fun i => Polynomial.monomial i (q.coeff i)) p.natDegree).trans
      (q.as_sum_range' p.natDegree hlt).symm

theorem irreducible_iff (p : Polynomial ℤ) (hp : p.Monic) (hpos : 0 < p.natDegree) :
    Irreducible (p.map (Int.castRingHom ℚ)) ↔
      ¬ ∃ a ∈ candidates p, ∃ b ∈ candidates p, a.Monic ∧ b.Monic ∧
        0 < a.natDegree ∧ 0 < b.natDegree ∧ a * b = p := by
  rw [Q472.FieldModel.Gauss.irreducible_iff p hp hpos]
  constructor
  · rintro h ⟨a, _, b, _, ha, hb, hda, hdb, hab⟩
    exact h ⟨a, b, ha, hb, hda, hdb, hab⟩
  · rintro h ⟨a, b, ha, hb, hda, hdb, hab⟩
    have hdeg : p.natDegree = a.natDegree + b.natDegree := by
      rw [← hab, ha.natDegree_mul hb]
    have hma := proper_factor_mem p a hp ⟨b, hab.symm⟩ hda (by omega)
    have hmb := proper_factor_mem p b hp ⟨a, hab.symm.trans (mul_comm _ _)⟩ hdb (by omega)
    exact h ⟨a, hma, b, hmb, ha, hb, hda, hdb, hab⟩

end Q472.FieldModel.Kronecker
