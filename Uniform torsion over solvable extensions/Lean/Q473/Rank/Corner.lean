import Mathlib

/-!
The ring-theoretic part of Lemma 2.  One index records an integral ring and
one of its occurring conjugacy classes of projections.  The order may be
noncommutative.  No finiteness of the units or of all the projections is used.
-/

namespace Q473.Rank

universe u v w z

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- The integral equations for maps between the two summands of a projection. -/
structure CornerPair (e x y : R) (n : ℕ) : Prop where
  idem : e * e = e
  forward : (1 - e) * x * e = x
  backward : e * y * (1 - e) = y
  left : y * x = (n : R) * e
  right : x * y = (n : R) * (1 - e)

/-- A positive integral multiplier for the two corner maps. -/
def CornerMultiplier (e : R) (n : ℕ) : Prop :=
  0 < n ∧ ∃ x y : R, CornerPair e x y n

theorem CornerPair.map {e x y : R} {n : ℕ} (h : CornerPair e x y n)
    (f : R →+* S) : CornerPair (f e) (f x) (f y) n where
  idem := by simpa only [map_mul] using congrArg f h.idem
  forward := by simpa only [map_mul, map_sub, map_one] using congrArg f h.forward
  backward := by simpa only [map_mul, map_sub, map_one] using congrArg f h.backward
  left := by simpa only [map_mul, map_natCast] using congrArg f h.left
  right := by
    simpa only [map_mul, map_natCast, map_sub, map_one] using congrArg f h.right

theorem CornerMultiplier.map {e : R} {n : ℕ} (h : CornerMultiplier e n)
    (f : R →+* S) : CornerMultiplier (f e) n := by
  obtain ⟨hn, x, y, hxy⟩ := h
  exact ⟨hn, f x, f y, hxy.map f⟩

/-- Conjugating a projection transports the maps with the same multiplier. -/
theorem CornerMultiplier.conjugate {e : R} {n : ℕ} (h : CornerMultiplier e n)
    (a : Rˣ) : CornerMultiplier ((a : R) * e * (↑a⁻¹ : R)) n := by
  let f : R →+* R :=
    { toFun := fun b => (a : R) * b * (↑a⁻¹ : R)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by intro b c; simp [mul_assoc]
      map_add' := by intro b c; simp [mul_add, add_mul] }
  exact h.map f

private theorem scaled_corner {p q x : S} (h : p * x * q = x) (a : ℕ) :
    p * ((a : S) * x) * q = (a : S) * x := by
  rw [← mul_assoc p, ← Nat.cast_comm a p, mul_assoc (a : S) p x,
    mul_assoc (a : S) (p * x) q, h]

private theorem scaled_product (x y : S) (a b : ℕ) :
    ((a : S) * x) * ((b : S) * y) = ((a * b : ℕ) : S) * (x * y) := by
  rw [Nat.cast_mul, mul_assoc (a : S) x, ← mul_assoc x,
    ← Nat.cast_comm b x, mul_assoc (b : S), mul_assoc (a : S)]

/-- An injection into a larger ring admitting elementwise denominators
turns an equivalence there into integral maps with a common multiplier.
The two denominators need not coincide. -/
theorem corner_clear_denominators (f : R →+* S) (hf : Function.Injective f)
    (hden : ∀ t : S, ∃ a : ℕ, 0 < a ∧ ∃ r : R, f r = (a : S) * t)
    {e : R} (he : ∃ x y : S, CornerPair (f e) x y 1) :
    ∃ n : ℕ, CornerMultiplier e n := by
  obtain ⟨x, y, h⟩ := he
  obtain ⟨a, ha, X, hX⟩ := hden x
  obtain ⟨b, hb, Y, hY⟩ := hden y
  refine ⟨a * b, Nat.mul_pos ha hb, X, Y, ?_⟩
  constructor
  · apply hf
    rw [map_mul, h.idem]
  · apply hf
    rw [map_mul, map_mul, map_sub, map_one, hX]
    exact scaled_corner h.forward a
  · apply hf
    rw [map_mul, map_mul, map_sub, map_one, hY]
    exact scaled_corner h.backward b
  · apply hf
    rw [map_mul, hY, hX, scaled_product, h.left, Nat.cast_one, one_mul,
      Nat.mul_comm b a, map_mul, map_natCast]
  · apply hf
    rw [map_mul, hX, hY, scaled_product, h.right, Nat.cast_one, one_mul,
      map_mul, map_natCast, map_sub, map_one]

/-- The first composition kills the kernel on the projected summand. -/
theorem CornerPair.annihilates_kernel {e x y : R} {n : ℕ} (h : CornerPair e x y n)
    {M : Type w} [AddCommGroup M] [Module R M] {m : M}
    (he : e • m = m) (hx : x • m = 0) : n • m = 0 := by
  have hzero : (y * x) • m = 0 := by rw [mul_smul, hx, smul_zero]
  rw [h.left, mul_smul, he, Nat.cast_smul_eq_nsmul] at hzero
  exact hzero

/-- The element x carries the first summand into the complementary one. -/
theorem CornerPair.maps_summand {e x y : R} {n : ℕ} (h : CornerPair e x y n)
    {M : Type w} [AddCommGroup M] [Module R M] {m : M} (he : e • m = m) :
    (1 - e) • (x • m) = x • m := by
  calc
    _ = ((1 - e) * x * e) • m := by rw [mul_smul, he, mul_smul]
    _ = x • m := by rw [h.forward]

/-- Apply the torsion estimate only on the source summand. The finiteness
of the kernel is part of the conclusion, even for an infinite module. -/
theorem bounded_corner_kernel {e : R} {B g : ℕ}
    (h : ∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n)
    (M : Type w) [AddCommGroup M] [Module R M]
    (htorsion : ∀ n : ℕ, 0 < n →
      {m : M | e • m = m ∧ n • m = 0}.Finite ∧
      {m : M | e • m = m ∧ n • m = 0}.ncard ≤ n ^ (2 * g)) :
    ∃ (n : ℕ) (x y : R), 0 < n ∧ n ≤ B ∧ CornerPair e x y n ∧
      {m : M | e • m = m ∧ x • m = 0}.Finite ∧
      {m : M | e • m = m ∧ x • m = 0}.ncard ≤ B ^ (2 * g) := by
  obtain ⟨n, hle, hn, x, y, hxy⟩ := h
  obtain ⟨hfin, hcard⟩ := htorsion n hn
  have hsub : {m : M | e • m = m ∧ x • m = 0} ⊆
      {m : M | e • m = m ∧ n • m = 0} := by
    intro m hm
    exact ⟨hm.1, hxy.annihilates_kernel hm.1 hm.2⟩
  exact ⟨n, x, y, hn, hle, hxy, hfin.subset hsub,
    (Set.ncard_le_ncard hsub hfin).trans (hcard.trans (Nat.pow_le_pow_left hle _))⟩

/-- Representatives range over a finite list of pairs (ring, class).
The target ring and the conjugating unit are arbitrary. -/
theorem uniform_corner_multiplier {ι : Type w} [Finite ι]
    (A : ι → Type u) [∀ i, Ring (A i)] (p : ∀ i, A i)
    (h : ∀ i, ∃ n : ℕ, CornerMultiplier (p i) n) :
    ∃ B : ℕ, 0 < B ∧ ∀ (T : Type v) [Ring T] (e : T),
      (∃ (i : ι) (φ : A i ≃+* T) (a : Tˣ),
        e = (a : T) * φ (p i) * (↑a⁻¹ : T)) →
      ∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n := by
  classical
  letI := Fintype.ofFinite ι
  choose n hn using h
  refine ⟨Finset.univ.sup n + 1, Nat.succ_pos _, ?_⟩
  intro T _ e he
  obtain ⟨i, φ, a, rfl⟩ := he
  have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (f := n) (Finset.mem_univ i)
  exact ⟨n i, Nat.le_succ_of_le hle, ((hn i).map φ.toRingHom).conjugate a⟩

/-- The bound starting with rational equivalences in the representatives.
For dimension at most g, the same B bounds the degree by B ^ (2 * g)
whenever the kernel has the usual torsion-cardinality estimate. -/
theorem uniform_corner_of_rational_equivalence {ι : Type w} [Finite ι]
    (A : ι → Type u) [∀ i, Ring (A i)] (p : ∀ i, A i)
    (D : ι → Type z) [∀ i, Ring (D i)] (f : ∀ i, A i →+* D i)
    (hf : ∀ i, Function.Injective (f i))
    (hden : ∀ i, ∀ t : D i, ∃ a : ℕ, 0 < a ∧ ∃ r : A i, f i r = (a : D i) * t)
    (he : ∀ i, ∃ x y : D i, CornerPair (f i (p i)) x y 1) :
    ∃ B : ℕ, 0 < B ∧ ∀ (T : Type v) [Ring T] (e : T),
      (∃ (i : ι) (φ : A i ≃+* T) (a : Tˣ),
        e = (a : T) * φ (p i) * (↑a⁻¹ : T)) →
      ∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n :=
  uniform_corner_multiplier A p fun i =>
    corner_clear_denominators (f i) (hf i) (hden i) (he i)

end Q473.Rank
