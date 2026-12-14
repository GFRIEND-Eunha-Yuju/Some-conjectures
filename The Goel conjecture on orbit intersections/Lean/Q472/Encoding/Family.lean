import Q472.Encoding.Enumerate
import Q472.Encoding.Lift
import Q472.Encoding.Pool
import Q472.Encoding.Weighted

/-!
Every possible signed subsum is one test. A single weight vector passes
all tests at a given pair of indices. The finite list of eligible weight
vectors depends only on the dimensions and the number of summands.
-/

namespace Q472.Encoding.Family

open Q472.Pairing.Matching Q472.Spectral Q472.Arithmetic.Readout Q472.Height.Blocks

variable {K I J ι : Type*} [Field K] [NumberField K]
    [Fintype I] [Fintype J] [Fintype ι] [DecidableEq ι]

noncomputable def polynomials (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (w : ι → ℕ) : I ⊕ J → Polynomial K :=
  Sum.elim (fun i => Weighted.poly (fun l => (w l : K)) (P i))
    (fun j => -Weighted.poly (fun l => (w l : K)) (Q j))

def index (n m : ℕ) : I ⊕ J → ℕ :=
  Sum.elim (fun _ => n) (fun _ => m)

theorem project_term (a : I → Kˣ) (b : J → Kˣ)
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (n m : ℕ) (w : ι → ℕ) (z : I ⊕ J) :
    Weighted.project (fun l => (w l : K)) (signed (Lift.raw a P n) (Lift.raw b Q m) z) =
      (polynomials P Q w z).eval (index n m z : K) *
        (Sum.elim a b z : Kˣ).val ^ index n m z := by
  cases z with
  | inl i =>
    change Weighted.project (fun l => (w l : K))
      ((a i : K) ^ n • (fun l => (P i l).eval (n : K))) =
      (Weighted.poly (fun l => (w l : K)) (P i)).eval (n : K) * (a i : K) ^ n
    rw [Weighted.project_smul, Weighted.eval_poly]
  | inr j =>
    change Weighted.project (fun l => (w l : K))
      (-((b j : K) ^ m • (fun l => (Q j l).eval (m : K)))) =
      (-Weighted.poly (fun l => (w l : K)) (Q j)).eval (m : K) * (b j : K) ^ m
    rw [map_neg, Weighted.project_smul, Polynomial.eval_neg, Weighted.eval_poly, neg_mul]

theorem choose_weight (coords : List ι) (hcoords : ∀ i, i ∈ coords)
    (v : I ⊕ J → ι → K) :
    ∃ w ∈ Enumerate.weights (Fintype.card I + Fintype.card J) coords,
      ∀ s : Finset (I ⊕ J), (∑ z ∈ s, v z) = 0 ↔
        (∑ z ∈ s, Weighted.project (fun l => (w l : K)) (v z)) = 0 := by
  classical
  obtain ⟨u, hu, he⟩ := Pool.exists_weight (fun s : Finset (I ⊕ J) => ∑ z ∈ s, v z)
  choose w hw hw' using fun l =>
    (Avoid.mem_candidates_iff K (Finset (I ⊕ J)) (u l)).mp (hu l)
  refine ⟨w, Enumerate.mem_weights _ coords hcoords w ?_, ?_⟩
  · intro i
    simpa only [Fintype.card_finset, Fintype.card_sum] using hw i
  · intro s
    rw [← map_sum, Weighted.project_apply]
    simpa only [hw'] using (he s).symm

/-- Produce the polynomial values, units and equivalences of all subsums
required by the arithmetic matching theorem. -/
theorem encode (coords : List ι) (hcoords : ∀ i, i ∈ coords)
    (σ : K →+* ℂ) (a : I → Kˣ) (b : J → Kˣ)
    (P : I → ι → Polynomial K) (Q : J → ι → Polynomial K)
    (x : I → ℕ → ι → ℂ) (y : J → ℕ → ι → ℂ)
    (hP : ∀ i n l, x i n l = σ ((P i l).eval (n : K)))
    (hQ : ∀ j m l, y j m l = σ ((Q j l).eval (m : K)))
    (n m : ℕ)
    (hleft : ∀ i, term (roots σ a) x n i ≠ 0)
    (hright : ∀ j, term (roots σ b) y m j ≠ 0) :
    ∃ w ∈ Enumerate.weights (Fintype.card I + Fintype.card J) coords,
      ∃ c : I ⊕ J → Kˣ,
        (∀ z, ∃ k ≤ max n m, (c z : K) = (polynomials P Q w z).eval (k : K)) ∧
        ∀ s : Finset (I ⊕ J),
          (∑ z ∈ s, signed (term (roots σ a) x n) (term (roots σ b) y m) z) = 0 ↔
          (∑ z ∈ s, (terms (Sum.elim a b) c n m z : K)) = 0 := by
  classical
  obtain ⟨w, hw, hs⟩ := choose_weight coords hcoords (signed (Lift.raw a P n) (Lift.raw b Q m))
  have he (s : Finset (I ⊕ J)) :
      (∑ z ∈ s, signed (term (roots σ a) x n) (term (roots σ b) y m) z) = 0 ↔
      (∑ z ∈ s, (polynomials P Q w z).eval (index n m z : K) *
        (Sum.elim a b z : Kˣ).val ^ index n m z) = 0 := by
    rw [Lift.signed_zero_iff σ a b P Q x y hP hQ n m s, hs s]
    simp only [project_term a b P Q n m w]
  have hn (z : I ⊕ J) : (polynomials P Q w z).eval (index n m z : K) ≠ 0 := by
    intro hz
    have h := (he {z}).mpr (by rw [Finset.sum_singleton, hz, zero_mul])
    rw [Finset.sum_singleton] at h
    cases z with
    | inl i => exact hleft i h
    | inr j => exact (neg_ne_zero.mpr (hright j)) h
  refine ⟨w, hw, fun z => Units.mk0 _ (hn z), ?_, ?_⟩
  · intro z
    refine ⟨index n m z, ?_, rfl⟩
    cases z with
    | inl i => exact le_max_left n m
    | inr j => exact le_max_right n m
  · intro s
    simpa only [terms, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, index] using he s

end Q472.Encoding.Family
