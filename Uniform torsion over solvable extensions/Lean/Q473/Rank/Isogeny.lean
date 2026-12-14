import Mathlib
import Q473.Rank.Corner
import Q473.Rank.Idempotent

/-!
Section 4, Lemma 2. The labels encode the input on isomorphism types
of integral right modules. Only labels realized by rationally equivalent
complementary projections are used in the choice of denominators.
-/

namespace Q473.Rank

universe u v w z

variable {R : Type u} {S : Type v} {ι : Type w} [Ring R] [Ring S]

/-- A finite label set suffices if each label identifies at most one
isomorphism class of right ideals of idempotents. -/
structure RightIdealLabels (R : Type u) [Ring R] (ι : Type w) where
  label : R → ι
  equiv : ∀ e p : R, e * e = e → p * p = p → label e = label p →
    Nonempty (idempotentRightIdeal e ≃ₗ[Rᵐᵒᵖ] idempotentRightIdeal p)

private theorem complement_idem {e : R} (he : e * e = e) :
    (1 - e) * (1 - e) = 1 - e := by
  rw [mul_sub, mul_one, sub_mul, one_mul, he, sub_self, sub_zero]

theorem RightIdealLabels.conjugate (L : RightIdealLabels R ι) {p e : R}
    (hp : p * p = p) (he : e * e = e)
    (h : (L.label p, L.label (1 - p)) = (L.label e, L.label (1 - e))) :
    ∃ a : Rˣ, (a : R) * p * (↑a⁻¹ : R) = e := by
  obtain ⟨φ⟩ := L.equiv p e hp he (congrArg Prod.fst h)
  obtain ⟨ψ⟩ := L.equiv (1 - p) (1 - e) (complement_idem hp) (complement_idem he)
    (congrArg Prod.snd h)
  exact unit_conjugate_of_rightIdeal_equivs hp he φ ψ

/-- A single integral ring. The hypothesis in the larger ring implies
idempotence by injectivity, so it need not be imposed separately. -/
theorem uniform_multiplier_of_rightIdeal_labels [Finite ι] (L : RightIdealLabels R ι)
    (f : R →+* S) (hf : Function.Injective f)
    (hden : ∀ t : S, ∃ a : ℕ, 0 < a ∧ ∃ r : R, f r = (a : S) * t) :
    ∃ B : ℕ, 0 < B ∧ ∀ e : R, (∃ x y : S, CornerPair (f e) x y 1) →
      ∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n := by
  classical
  let J := {j : ι × ι // ∃ p : R, (L.label p, L.label (1 - p)) = j ∧
    ∃ x y : S, CornerPair (f p) x y 1}
  have hrep : ∀ j : J, ∃ p : R, (L.label p, L.label (1 - p)) = j.val ∧
      ∃ x y : S, CornerPair (f p) x y 1 := fun j => j.property
  choose p hp using hrep
  obtain ⟨B, hB, hb⟩ := uniform_corner_of_rational_equivalence
    (fun _ : J => R) p (fun _ : J => S) (fun _ => f)
    (fun _ => hf) (fun _ => hden) (fun j => (hp j).2)
  refine ⟨B, hB, ?_⟩
  intro e he
  let j : J := ⟨(L.label e, L.label (1 - e)), e, rfl, he⟩
  have hid : ∀ q : R, (∃ x y : S, CornerPair (f q) x y 1) → q * q = q := by
    rintro q ⟨x, y, hxy⟩
    apply hf
    rw [map_mul, hxy.idem]
  obtain ⟨a, ha⟩ := L.conjugate (hid (p j) (hp j).2) (hid e he) (hp j).1
  exact hb R e ⟨j, RingEquiv.refl R, a, ha.symm⟩

/-- The degree estimate for the projected kernel, with a single bound
independent of the projection, module and rational corner witnesses. -/
theorem uniform_kernel_of_rightIdeal_labels [Finite ι] (L : RightIdealLabels R ι)
    (f : R →+* S) (hf : Function.Injective f)
    (hden : ∀ t : S, ∃ a : ℕ, 0 < a ∧ ∃ r : R, f r = (a : S) * t) :
    ∃ B : ℕ, 0 < B ∧ ∀ e : R, (∃ x y : S, CornerPair (f e) x y 1) →
      ∀ (M : Type z) [AddCommGroup M] [Module R M] (g : ℕ),
      (∀ n : ℕ, 0 < n →
        {m : M | e • m = m ∧ n • m = 0}.Finite ∧
        {m : M | e • m = m ∧ n • m = 0}.ncard ≤ n ^ (2 * g)) →
      ∃ (n : ℕ) (x y : R), 0 < n ∧ n ≤ B ∧ CornerPair e x y n ∧
        {m : M | e • m = m ∧ x • m = 0}.Finite ∧
        {m : M | e • m = m ∧ x • m = 0}.ncard ≤ B ^ (2 * g) := by
  obtain ⟨B, hB, hb⟩ := uniform_multiplier_of_rightIdeal_labels L f hf hden
  refine ⟨B, hB, ?_⟩
  intro e he M _ _ g ht
  exact bounded_corner_kernel (hb e he) M ht

universe t m

/-- A finite family of possible integral rings suffices. The actual ring
`T` need only be isomorphic to one family member. Rational equivalence is
tested on that member, and the kernel estimate is obtained in `T` itself. -/
theorem uniform_isogeny_of_finite_ring_models {I : Type t} [Finite I]
    (A : I → Type u) [∀ i, Ring (A i)]
    (D : I → Type v) [∀ i, Ring (D i)]
    (J : I → Type w) [∀ i, Finite (J i)]
    (L : ∀ i, RightIdealLabels (A i) (J i))
    (f : ∀ i, A i →+* D i) (hf : ∀ i, Function.Injective (f i))
    (hden : ∀ i, ∀ s : D i, ∃ a : ℕ, 0 < a ∧ ∃ r : A i, f i r = (a : D i) * s) :
    ∃ B : ℕ, 0 < B ∧ ∀ (i : I) (T : Type z) [Ring T] (φ : A i ≃+* T) (e : T),
      (∃ x y : D i, CornerPair (f i (φ.symm e)) x y 1) →
      (∃ n : ℕ, n ≤ B ∧ CornerMultiplier e n) ∧
      ∀ (M : Type m) [AddCommGroup M] [Module T M] (g : ℕ),
      (∀ n : ℕ, 0 < n →
        {a : M | e • a = a ∧ n • a = 0}.Finite ∧
        {a : M | e • a = a ∧ n • a = 0}.ncard ≤ n ^ (2 * g)) →
      ∃ (n : ℕ) (x y : T), 0 < n ∧ n ≤ B ∧ CornerPair e x y n ∧
        {a : M | e • a = a ∧ x • a = 0}.Finite ∧
        {a : M | e • a = a ∧ x • a = 0}.ncard ≤ B ^ (2 * g) := by
  classical
  letI := Fintype.ofFinite I
  choose b hb using fun i => uniform_multiplier_of_rightIdeal_labels (L i) (f i) (hf i) (hden i)
  refine ⟨Finset.univ.sup b + 1, Nat.succ_pos _, ?_⟩
  intro i T _ φ e he
  obtain ⟨n, hle, hn⟩ := (hb i).2 (φ.symm e) he
  have hsup : b i ≤ Finset.univ.sup b := Finset.le_sup (f := b) (Finset.mem_univ i)
  have hmap : CornerMultiplier (φ (φ.symm e)) n := hn.map φ.toRingHom
  rw [φ.apply_symm_apply] at hmap
  have hbound : ∃ k : ℕ, k ≤ Finset.univ.sup b + 1 ∧ CornerMultiplier e k :=
    ⟨n, Nat.le_succ_of_le (hle.trans hsup), hmap⟩
  refine ⟨hbound, ?_⟩
  intro M _ _ g ht
  exact bounded_corner_kernel hbound M ht

end Q473.Rank
