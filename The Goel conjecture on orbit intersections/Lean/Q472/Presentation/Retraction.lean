import Q472.Presentation.Joint
import Q472.Presentation.Columns
import Q472.Presentation.Splitting

/-!
# Q472. Computing a projection along the kernel of an integral map

The identity Y ∘ ι = D • id with D positive reduces the condition that
B kills the kernel of Y to D • B = B ∘ ι ∘ Y. Both this identity and
Y ∘ B = Y can be tested on the standard basis. Splitting guarantees
termination of the search through integer column tables.
-/

namespace Q472.Presentation.Retraction

variable {s r : ℕ}

private theorem expansion (x : Fin s → ℤ) :
    (∑ i, x i • (Pi.single i (1 : ℤ) : Fin s → ℤ)) = x := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp [zsmul_eq_mul]
  · intro i _ hij
    simp [Pi.single_apply, hij, Ne.symm hij]
  · simp

def test (Y : (Fin s → ℤ) →+ (Fin r → ℤ)) (ι : (Fin r → ℤ) →+ (Fin s → ℤ))
    (D : ℕ) (B : (Fin s → ℤ) →+ (Fin s → ℤ)) : Bool :=
  decide (∀ i : Fin s,
    Y (B (Pi.single i (1 : ℤ))) = Y (Pi.single i (1 : ℤ)) ∧
    D • B (Pi.single i (1 : ℤ)) = B (ι (Y (Pi.single i (1 : ℤ)))))

theorem test_iff (Y : (Fin s → ℤ) →+ (Fin r → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ) (hpos : 0 < D)
    (hD : ∀ y, Y (ι y) = D • y) (B : (Fin s → ℤ) →+ (Fin s → ℤ)) :
    test Y ι D B = true ↔ (∀ x, Y (B x) = Y x) ∧ ∀ x, Y x = 0 → B x = 0 := by
  unfold test
  rw [decide_eq_true_eq]
  constructor
  · intro hb
    constructor
    · intro x
      rw [← expansion x]
      simp only [map_sum, map_zsmul]
      apply Finset.sum_congr rfl
      intro i _
      rw [(hb i).1]
    · intro x hx
      have he : D • B x = B (ι (Y x)) := by
        rw [← expansion x]
        simp only [map_sum, map_zsmul, Finset.smul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [smul_comm D (x i), (hb i).2]
      rw [hx, map_zero, map_zero] at he
      funext i
      have hi := congrFun he i
      change D • (B x i) = (0 : ℤ) at hi
      rw [nsmul_eq_mul] at hi
      exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hpos.ne')
  · rintro ⟨hpres, hzero⟩ i
    refine ⟨hpres _, ?_⟩
    have he := hzero (D • Pi.single i (1 : ℤ) - ι (Y (Pi.single i (1 : ℤ))))
      (by rw [map_sub, map_nsmul, hD, sub_self])
    rw [map_sub, map_nsmul, sub_eq_zero] at he
    exact he

/-- Unused codes give the zero matrix, subject to the same test. -/
def candidate (s n : ℕ) : (Fin s → ℤ) →+ (Fin s → ℤ) :=
  Columns.columns ((Encodable.decode (α := Fin s → Fin s → ℤ) n).getD (fun _ _ => 0))

theorem exists_code (Y : (Fin s → ℤ) →+ (Fin r → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ) (hpos : 0 < D)
    (hD : ∀ y, Y (ι y) = D • y) :
    ∃ n : ℕ, test Y ι D (candidate s n) = true := by
  obtain ⟨B, hpres, hzero⟩ := Splitting.exists_projection Y
  obtain ⟨u, hu⟩ := Columns.columns_of_hom B
  refine ⟨Encodable.encode u, ?_⟩
  have hc : candidate s (Encodable.encode u) = B := by
    simp [candidate, Encodable.encodek, hu]
  rw [hc]
  exact (test_iff Y ι D hpos hD B).mpr ⟨hpres, hzero⟩

/-- Search for the least code passing the two finite tests. -/
def select (Y : (Fin s → ℤ) →+ (Fin r → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ) (hpos : 0 < D)
    (hD : ∀ y, Y (ι y) = D • y) : (Fin s → ℤ) →+ (Fin s → ℤ) :=
  candidate s (Nat.find (exists_code Y ι D hpos hD))

theorem select_spec (Y : (Fin s → ℤ) →+ (Fin r → ℤ))
    (ι : (Fin r → ℤ) →+ (Fin s → ℤ)) (D : ℕ) (hpos : 0 < D)
    (hD : ∀ y, Y (ι y) = D • y) :
    (∀ x, Y (select Y ι D hpos hD x) = Y x) ∧
      ∀ x, Y x = 0 → select Y ι D hpos hD x = 0 :=
  (test_iff Y ι D hpos hD _).mp (Nat.find_spec (exists_code Y ι D hpos hD))

end Q472.Presentation.Retraction
