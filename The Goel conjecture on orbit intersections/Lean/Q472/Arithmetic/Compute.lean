import Q472.Arithmetic.MonicList

/-!
# Computing denominators and annihilator lists

All searches run over integer lists or pairs of natural numbers and
integer lists. Termination uses algebraicity and integral multiples.
The tests only use exact equality in the represented number field.
-/

namespace Q472.Arithmetic.Compute

open NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem algebraic (x : K) : IsAlgebraic ℤ x := by
  obtain ⟨n, hn, _, hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  have hne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnint : IsIntegral ℤ (algebraMap ℤ K (n : ℤ)) := by apply isIntegral_algebraMap
  have ha : IsAlgebraic ℤ (n : K) := by simpa using hnint.isAlgebraic
  exact IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hne) ha hi.isAlgebraic

def pair (k : ℕ) : ℕ × List ℤ := (Encodable.decode k).getD (0, [])

variable [DecidableEq K]

def test (x : K) (k : ℕ) : Bool :=
  let y := ((pair k).1 : K) * x
  decide (0 < (pair k).1) &&
    decide (y ^ (pair k).2.length + Enumerate.horner y (pair k).2 = 0)

theorem test_iff (x : K) (k : ℕ) : test x k = true ↔
    0 < (pair k).1 ∧ (((pair k).1 : K) * x) ^ (pair k).2.length +
      Enumerate.horner (((pair k).1 : K) * x) (pair k).2 = 0 := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq]

theorem exists_test (x : K) : ∃ k, test x k = true := by
  obtain ⟨n, hn, _, hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  obtain ⟨l, hl⟩ := (MonicList.integral_iff _).mp hi
  refine ⟨Encodable.encode (n, l), ?_⟩
  have he : pair (Encodable.encode (n, l)) = (n, l) := by simp [pair]
  rw [test_iff, he]
  exact ⟨Nat.pos_of_ne_zero hn, hl⟩

def denominator (x : K) : ℕ := (pair (Nat.find (exists_test x))).1

theorem denominator_spec (x : K) :
    0 < denominator x ∧ IsIntegral ℤ ((denominator x : K) * x) := by
  have h := (test_iff x _).mp (Nat.find_spec (exists_test x))
  unfold denominator
  exact ⟨h.1, (MonicList.integral_iff _).mpr
    ⟨(pair (Nat.find (exists_test x))).2, h.2⟩⟩

def annihilator (x : K) : List ℤ := Enumerate.find x (algebraic x)

theorem certified (x : K) : ExactField.Certified (annihilator x) x :=
  Enumerate.certified x (algebraic x)

theorem enlarge {l t : List ℤ} {x : K} (h : ExactField.Certified l x) (ht : l ⊆ t) :
    ExactField.Certified t x := by
  obtain ⟨f, hf, he, hc⟩ := h
  exact ⟨f, hf, he, fun k hk => ht (hc k hk)⟩

def upperEntries (x : K) : List ℤ :=
  (denominator x : ℤ) :: annihilator ((denominator x : K) * x)

theorem upper (x : K) {entries : List ℤ} (h : upperEntries x ⊆ entries) :
    Certificates.Upper (Catalog.limit entries) x := by
  obtain ⟨hn, hi⟩ := denominator_spec x
  refine ExactField.upper (n := denominator x) ⟨(denominator x : K) * x, hi⟩ hn
    (h (List.mem_cons_self ..)) rfl ?_
  exact enlarge (certified _) (fun _ hk => h (List.mem_cons_of_mem _ hk))

end Q472.Arithmetic.Compute
