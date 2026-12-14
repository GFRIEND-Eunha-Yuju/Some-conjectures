import Q476.AlgoMonomialBasis
import Q476.AlgoSampleOracle
import Q476.AlgoRecover

/-! Search for the first degree in which two linear forms generate the
next homogeneous piece. A single system of bilinear equations uses a
determining sample and shares both linear forms across all monomials. -/

namespace Q476.Algo

open MvPolynomial

variable {K : Type*} [Field K] {d : ℕ}

def ReductionStep (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ) : Prop :=
  ∃ L M : MvPolynomial (Fin d) K, L.IsHomogeneous 1 ∧ M.IsHomogeneous 1 ∧
    ∀ p ∈ homogeneousSubmodule (Fin d) K (r + 1),
      ∃ q ∈ homogeneousSubmodule (Fin d) K r,
      ∃ u ∈ homogeneousSubmodule (Fin d) K r, p - L * q - M * u ∈ I

namespace ReductionSearch

def form (d n : ℕ) (c : Fin (monomialCount d n) → K) : PolyExpr (Fin d) K :=
  combination (monomialBasis d n) c

theorem form_eq (d n : ℕ) (c : Fin (monomialCount d n) → K) :
    (form d n c).toMv = ∑ i, C (c i) * (monomialBasis (K := K) d n i).toMv := by
  simp only [form, combination, UnitIdeal.sumExpr_toMv, List.map_ofFn,
    Function.comp_def, List.sum_ofFn, PolyExpr.toMv]

theorem form_hom (d n : ℕ) (c : Fin (monomialCount d n) → K) :
    (form d n c).toMv.IsHomogeneous n := by
  rw [form_eq]
  exact monomialBasis_linear_homogeneous d n c

theorem form_onto [CharZero K] (n : ℕ) (p : MvPolynomial (Fin d) K)
    (hp : p.IsHomogeneous n) : ∃ c, (form d n c).toMv = p := by
  obtain ⟨c, hc⟩ := monomialBasis_spans d n p hp
  refine ⟨c, MvPolynomial.funext ?_⟩
  intro x
  rw [← PolyExpr.value_eq_eval, form, combination_value, hc x]

/-- One block contains the coefficients of a linear form followed by
the coefficients of one multiplier per monomial. -/
abbrev Block (d r : ℕ) :=
  Fin (monomialCount d 1) ⊕ (Fin (monomialCount d (r + 1)) × Fin (monomialCount d r))

abbrev Variables (d r : ℕ) := Block d r ⊕ Block d r

def evaluateAt {σ : Type} (n : ℕ) (x : Fin d → K) (slot : Fin (monomialCount d n) → σ) :
    PolyExpr σ K :=
  (combination (fun i => .var i) (fun i => (monomialBasis d n i).value x)).reindex slot

theorem evaluateAt_value {σ : Type} (n : ℕ) (x : Fin d → K)
    (slot : Fin (monomialCount d n) → σ) (z : σ → K) :
    (evaluateAt n x slot).value z = eval x (form d n (fun j => z (slot j))).toMv := by
  rw [evaluateAt, PolyExpr.value_reindex, combination_value, ← PolyExpr.value_eq_eval,
    form, combination_value]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

def productAt (r : ℕ) (x : Fin d → K) (i : Fin (monomialCount d (r + 1)))
    (side : Block d r → Variables d r) : PolyExpr (Variables d r) K :=
  .mul (evaluateAt 1 x (fun j => side (.inl j)))
    (evaluateAt r x (fun j => side (.inr (i, j))))

def equation (r : ℕ) (x : Fin d → K) (i : Fin (monomialCount d (r + 1))) :
    PolyExpr (Variables d r) K :=
  .add (.add (.const ((monomialBasis d (r + 1) i).value x))
      (.mul (.const (-1)) (productAt r x i Sum.inl)))
    (.mul (.const (-1)) (productAt r x i Sum.inr))

def equations (r : ℕ) (S : List (Fin d → K)) : List (PolyExpr (Variables d r) K) :=
  S.flatMap fun x => (List.finRange (monomialCount d (r + 1))).map (equation r x)

theorem equations_iff (r : ℕ) (S : List (Fin d → K)) (z : Variables d r → K) :
    (∀ e ∈ equations r S, e.value z = 0) ↔
      ∀ i : Fin (monomialCount d (r + 1)), ∀ x ∈ S, (equation r x i).value z = 0 := by
  constructor
  · intro h i x hx
    exact h _ (List.mem_flatMap.mpr ⟨x, hx, List.mem_map.mpr ⟨i, by simp, rfl⟩⟩)
  · intro h e he
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact h i x hx

theorem equation_value (r : ℕ) (x : Fin d → K) (i : Fin (monomialCount d (r + 1)))
    (z : Variables d r → K) :
    (equation r x i).value z =
      eval x ((monomialBasis (K := K) d (r + 1) i).toMv -
        (form d 1 (fun j => z (.inl (.inl j)))).toMv *
          (form d r (fun j => z (.inl (.inr (i,j))))).toMv -
        (form d 1 (fun j => z (.inr (.inl j)))).toMv *
          (form d r (fun j => z (.inr (.inr (i,j))))).toMv) := by
  rw [map_sub, map_sub, map_mul, map_mul]
  simp only [equation, productAt, PolyExpr.value, evaluateAt_value, neg_one_mul, sub_eq_add_neg]
  rw [PolyExpr.value_eq_eval]

theorem residual_hom {r : ℕ} {p L M q u : MvPolynomial (Fin d) K}
    (hp : p.IsHomogeneous (r + 1)) (hL : L.IsHomogeneous 1) (hM : M.IsHomogeneous 1)
    (hq : q.IsHomogeneous r) (hu : u.IsHomogeneous r) :
    (p - L * q - M * u).IsHomogeneous (r + 1) := by
  have h₁ : (L * q).IsHomogeneous (r + 1) := by rw [mul_comm]; exact hq.mul hL
  have h₂ : (M * u).IsHomogeneous (r + 1) := by rw [mul_comm]; exact hu.mul hM
  exact (homogeneousSubmodule (Fin d) K (r + 1)).sub_mem
    ((homogeneousSubmodule (Fin d) K (r + 1)).sub_mem hp h₁) h₂

theorem extend_reduction [CharZero K] (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)
    (L M : MvPolynomial (Fin d) K) (hL : L.IsHomogeneous 1) (hM : M.IsHomogeneous 1)
    (q u : Fin (monomialCount d (r + 1)) → MvPolynomial (Fin d) K)
    (hq : ∀ i, (q i).IsHomogeneous r) (hu : ∀ i, (u i).IsHomogeneous r)
    (h : ∀ i, (monomialBasis (K := K) d (r + 1) i).toMv - L * q i - M * u i ∈ I) :
    ReductionStep I r := by
  refine ⟨L, M, hL, hM, ?_⟩
  intro p hp
  obtain ⟨c, rfl⟩ := form_onto (r + 1) p hp
  refine ⟨∑ i, C (c i) * q i,
    IsHomogeneous.sum _ _ _ (fun i _ => (hq i).C_mul (c i)),
    ∑ i, C (c i) * u i, IsHomogeneous.sum _ _ _ (fun i _ => (hu i).C_mul (c i)), ?_⟩
  rw [form_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply I.sum_mem
  intro i _
  have hi := I.mul_mem_left (C (c i)) (h i)
  rw [mul_sub, mul_sub, mul_left_comm (C (c i)) L, mul_left_comm (C (c i)) M] at hi
  exact hi

variable [Encodable K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

def sample (F : DNF (Fin d) K) (r : ℕ) :=
  SampleOracle.points F (monomialBasis d (r + 1))

theorem sample_iff (F : DNF (Fin d) K) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : ∀ n (p : MvPolynomial (Fin d) K), 0 < n → p.IsHomogeneous n →
      (p ∈ I ↔ ∀ x : Fin d → K, DNF.Holds F x → eval x p = 0))
    (r : ℕ) (p : MvPolynomial (Fin d) K) (hp : p.IsHomogeneous (r + 1)) :
    p ∈ I ↔ ∀ x ∈ sample F r, eval x p = 0 := by
  obtain ⟨c, hc⟩ := monomialBasis_spans d (r + 1) p hp
  rw [hI _ _ (Nat.succ_pos r) hp]
  simp only [hc]
  exact ((SampleOracle.points_spec F (monomialBasis d (r + 1))).2.2 c).symm

end ReductionSearch

open ReductionSearch

variable [Encodable K] [DecidableEq K] [CharZero K] [IsAlgClosed K]

def reductionCheck (F : DNF (Fin d) K) (r : ℕ) : Bool :=
  polynomialDecision (equations r (sample F r))

theorem reductionCheck_iff (F : DNF (Fin d) K) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : ∀ n (p : MvPolynomial (Fin d) K), 0 < n → p.IsHomogeneous n →
      (p ∈ I ↔ ∀ x : Fin d → K, DNF.Holds F x → eval x p = 0))
    (r : ℕ) : reductionCheck F r = true ↔ ReductionStep I r := by
  rw [reductionCheck, polynomialDecision_iff]
  constructor
  · rintro ⟨z,hz⟩
    have test := (equations_iff r _ z).mp hz
    refine extend_reduction I r
      (form d 1 (fun j => z (.inl (.inl j)))).toMv
      (form d 1 (fun j => z (.inr (.inl j)))).toMv
      (form_hom _ _ _) (form_hom _ _ _)
      (fun i => (form d r (fun j => z (.inl (.inr (i,j))))).toMv)
      (fun i => (form d r (fun j => z (.inr (.inr (i,j))))).toMv)
      (fun _ => form_hom _ _ _) (fun _ => form_hom _ _ _) ?_
    intro i
    apply (sample_iff F hI r _ (residual_hom (monomialBasis_homogeneous d (r + 1) i)
      (form_hom _ _ _) (form_hom _ _ _) (form_hom _ _ _) (form_hom _ _ _))).mpr
    intro x hx
    exact (equation_value r x i z).symm.trans (test i x hx)
  · rintro ⟨L,M,hL,hM,step⟩
    obtain ⟨a, ha⟩ := form_onto 1 L hL
    obtain ⟨b, hb⟩ := form_onto 1 M hM
    have row (i : Fin (monomialCount d (r + 1))) :
        ∃ c e : Fin (monomialCount d r) → K,
          (monomialBasis (K := K) d (r + 1) i).toMv -
            L * (form d r c).toMv - M * (form d r e).toMv ∈ I := by
      obtain ⟨q,hq,u,hu,h⟩ := step _ (monomialBasis_homogeneous d (r + 1) i)
      obtain ⟨c, hc⟩ := form_onto r q hq
      obtain ⟨e, he⟩ := form_onto r u hu
      exact ⟨c, e, by rw [hc, he]; exact h⟩
    choose c e he using row
    let z : Variables d r → K := Sum.elim (Sum.elim a (fun ij => c ij.1 ij.2))
      (Sum.elim b (fun ij => e ij.1 ij.2))
    refine ⟨z, (equations_iff r _ z).mpr ?_⟩
    intro i x hx
    rw [equation_value]
    change eval x ((monomialBasis d (r + 1) i).toMv - (form d 1 a).toMv *
      (form d r (c i)).toMv - (form d 1 b).toMv * (form d r (e i)).toMv) = 0
    rw [ha, hb]
    exact (sample_iff F hI r _ (residual_hom (monomialBasis_homogeneous d (r + 1) i)
      hL hM (form_hom d r (c i)) (form_hom d r (e i)))).mp (he i) x hx

def findReduction (F : DNF (Fin d) K) (halting : ∃ r, reductionCheck F r = true) : ℕ :=
  Nat.find halting

theorem findReduction_terminates (F : DNF (Fin d) K) {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : ∀ n (p : MvPolynomial (Fin d) K), 0 < n → p.IsHomogeneous n →
      (p ∈ I ↔ ∀ x : Fin d → K, DNF.Holds F x → eval x p = 0))
    (hex : ∃ r, ReductionStep I r) : ∃ r, reductionCheck F r = true := by
  obtain ⟨r, hr⟩ := hex
  exact ⟨r, (reductionCheck_iff F hI r).mpr hr⟩

theorem findReduction_spec (F : DNF (Fin d) K) (halting : ∃ r, reductionCheck F r = true)
    {I : Ideal (MvPolynomial (Fin d) K)}
    (hI : ∀ n (p : MvPolynomial (Fin d) K), 0 < n → p.IsHomogeneous n →
      (p ∈ I ↔ ∀ x : Fin d → K, DNF.Holds F x → eval x p = 0)) :
    ReductionStep I (findReduction F halting) :=
  (reductionCheck_iff F hI _).mp (Nat.find_spec halting)

end Q476.Algo
