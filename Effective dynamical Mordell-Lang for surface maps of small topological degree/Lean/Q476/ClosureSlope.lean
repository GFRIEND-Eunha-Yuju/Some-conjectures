import Q476.GeomPencilSpace
import Q476.GeomPivot
import Q476.GeomFree
import Q476.GeomCells
import Q476.GeomStars

/-! The eventual affine Hilbert formula for a homogeneous coordinate ring
of transcendence degree two. The slope counts the cells with two free indices. -/

namespace Q476.Algo

open MvPolynomial GeomCells GeomPivotBasis
open scoped Classical

attribute [local instance] MvPolynomial.gradedAlgebra

namespace PieceSlope

variable {K : Type*} [Field K] {d : ℕ} (I : Ideal (MvPolynomial (Fin d) K))

noncomputable def vector (a : Fin d →₀ ℕ) : MvPolynomial (Fin d) K ⧸ I :=
  Ideal.Quotient.mkₐ K I (monomial a 1)

theorem vector_add (a b : Fin d →₀ ℕ) :
    vector I (a + b) = vector I a * vector I b := by
  rw [vector, vector, vector, ← map_mul, monomial_mul_monomial, mul_one]

theorem vector_prod (a : Fin d →₀ ℕ) :
    vector I a = a.prod fun i n => (Ideal.Quotient.mkₐ K I (X i)) ^ n := by
  rw [vector, monomial_eq, C_1, one_mul]
  simp only [Finsupp.prod, map_prod, map_pow]

theorem piece_eq (n : ℕ) :
    GeomPencilSpace.piece I n = piece K Finsupp.degree (vector I) n := by
  have hs : homogeneousSubmodule (Fin d) K n =
      restrictSupport K {a : Fin d →₀ ℕ | a.degree = n} := by
    ext p
    rw [mem_homogeneousSubmodule, mem_restrictSupport_iff]
    constructor
    · intro h a ha
      change a.degree = n
      rw [Finsupp.degree_eq_weight_one]
      exact h (mem_support_iff.mp ha)
    · intro h a ha
      have hx : a.degree = n := h (mem_support_iff.mpr ha)
      rw [Finsupp.degree_eq_weight_one] at hx
      exact hx
  rw [GeomPencilSpace.piece, hs, restrictSupport_eq_span, Submodule.map_span,
    Set.image_image] <;> rfl

/-- Applying the homogeneous projection to a lifted relation discards all
terms of other degrees. The projected relation still holds modulo I. -/
theorem independent (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (m : MonomialOrder (Fin d)) :
    LinearIndepOn K (vector I) {a | standard K m.toSyn Finsupp.degree (vector I) a} := by
  refine (standard_linearIndepOn K m.toSyn (fun _ : Fin d →₀ ℕ => ()) (vector I) ()
    m.toSyn.injective).mono ?_
  intro a ha
  change standard K m.toSyn Finsupp.degree (vector I) a at ha
  refine ⟨rfl, ?_⟩
  change standard K m.toSyn (fun _ : Fin d →₀ ℕ => ()) (vector I) a
  intro h
  have hspan (s : Set (Fin d →₀ ℕ)) :
      Submodule.span K (vector I '' s) =
        (Submodule.span K ((fun b => monomial b (1 : K)) '' s)).map
          (Ideal.Quotient.mkₐ K I).toLinearMap := by
    rw [Submodule.map_span, Set.image_image] <;> rfl
  rw [hspan] at h
  obtain ⟨p, hp, he⟩ := Submodule.mem_map.mp h
  have hdiff : p - monomial a 1 ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sub, sub_eq_zero]
    exact he
  have hproj : Ideal.Quotient.mkₐ K I (homogeneousComponent a.degree p) = vector I a := by
    have hzero : Ideal.Quotient.mkₐ K I (homogeneousComponent a.degree (p - monomial a 1)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (homogeneousComponent_mem_of_mem hi hdiff _)
    have hm : (monomial a (1 : K)).IsHomogeneous a.degree := isHomogeneous_monomial _ rfl
    rw [map_sub, homogeneousComponent_eq_self hm, map_sub, sub_eq_zero] at hzero
    exact hzero
  apply ha
  rw [hspan]
  refine Submodule.mem_map.mpr ⟨homogeneousComponent a.degree p, ?_, hproj⟩
  clear he hproj hdiff
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, ⟨_, hlt⟩, rfl⟩ := hx
    have hm : (monomial b (1 : K)).IsHomogeneous b.degree := isHomogeneous_monomial _ rfl
    rw [homogeneousComponent_of_mem hm]
    split
    · rename_i hdeg
      exact Submodule.subset_span ⟨b, ⟨hdeg.symm, hlt⟩, rfl⟩
    · exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | smul k p _ hp => rw [map_smul]; exact Submodule.smul_mem _ k hp

theorem free_bound [I.IsPrime] (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (htr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 2)
    (m : MonomialOrder (Fin d)) (A : Finset (Fin d → ℕ))
    (hA : ∀ a, standard K m.toSyn Finsupp.degree (vector I) a ↔ Standard A a)
    (c : Cell A (cap A)) : Fintype.card (Free c.val) ≤ 2 := by
  have hind : AlgebraicIndependent K (fun i : Free c.val => Ideal.Quotient.mkₐ K I (X i.val)) := by
    apply GeomFree.independent_of_monomials
    refine GeomFree.independent_of_standard (fun i => Ideal.Quotient.mkₐ K I (X i))
      (standard K m.toSyn Finsupp.degree (vector I))
      (Function.Embedding.subtype (fun i => (c.val i).val = cap A)) ?_ ?_
    · intro a
      exact (hA _).mpr (standard_embDomain A (cap A) (le_cap A) c a)
    · have h := (independent I hi m).linearIndependent
      have heq : (fun a : {a // standard K m.toSyn Finsupp.degree (vector I) a} =>
          a.val.prod fun i n => (Ideal.Quotient.mkₐ K I (X i)) ^ n) =
          (fun a => vector I a.val) := funext fun a => (vector_prod I a.val).symm
      rw [heq]
      exact h
  have hc := hind.lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast, htr, Cardinal.lift_ofNat] at hc
  exact_mod_cast hc

variable {M : ℕ}

theorem total_expand (c : Fin d → Fin (M + 1)) (x : Free c → ℕ) :
    (∑ i, GeomCells.expand c x i) = (∑ i, base c i) + ∑ i, x i := by
  unfold GeomCells.expand
  rw [Finset.sum_add_distrib]
  apply congrArg (fun n => (∑ i, base c i) + n)
  let s := Finset.univ.filter (fun i => (c i).val = M)
  calc
    _ = ∑ i ∈ s, if h : (c i).val = M then x ⟨i, h⟩ else 0 := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi h
      exact dif_neg (fun he => h (Finset.mem_filter.mpr ⟨hi, he⟩))
    _ = _ := by
      refine Finset.sum_bij (fun i hi => (⟨i, (Finset.mem_filter.mp hi).2⟩ : Free c))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro i _ j _ h
        exact congrArg Subtype.val h
      · intro i _
        exact ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.prop⟩, rfl⟩
      · intro i hi
        exact dif_pos (Finset.mem_filter.mp hi).2

variable (A : Finset (Fin d → ℕ))

def weight (c : Cell A (cap A)) : ℕ := ∑ i, base c.val i

noncomputable def degreeEquiv (n : ℕ) (hn : ∀ c, weight A c ≤ n) :
    {a : Fin d → ℕ // Standard A a ∧ (∑ i, a i) = n} ≃
      Σ c : Cell A (cap A), {x : Free c.val → ℕ // (∑ i, x i) = n - weight A c} := by
  let separate : {a : Fin d → ℕ // Standard A a ∧ (∑ i, a i) = n} ≃
      {a : {a // Standard A a} // (∑ i, a.val i) = n} :=
    { toFun := fun a => ⟨⟨a.val, a.prop.1⟩, a.prop.2⟩
      invFun := fun a => ⟨a.val.val, a.val.prop, a.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let restrictCells :
      {z : (Σ c : Cell A (cap A), Free c.val → ℕ) // (∑ i, z.2 i) = n - weight A z.1} ≃
      {a : {a // Standard A a} // (∑ i, a.val i) = n} :=
    (standardEquiv A (cap A) (le_cap A)).symm.subtypeEquiv (by
      intro z
      rw [standardEquiv_symm_apply, total_expand]
      change (∑ i, z.2 i) = n - weight A z.1 ↔ weight A z.1 + (∑ i, z.2 i) = n
      have := hn z.1
      omega)
  refine (separate.trans restrictCells.symm).trans ?_
  exact
    { toFun := fun z => ⟨z.val.1, z.val.2, z.prop⟩
      invFun := fun z => ⟨⟨z.1, z.2.val⟩, z.2.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem linear_count (bound : ∀ c : Cell A (cap A), Fintype.card (Free c.val) ≤ 2) :
    ∃ D : ℕ, ∃ e : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Nat.card {a : Fin d → ℕ // Standard A a ∧ (∑ i, a i) = n} : ℝ) =
        (D : ℝ) * n + e := by
  let slope (c : Cell A (cap A)) : ℕ := if Fintype.card (Free c.val) = 2 then 1 else 0
  let intercept (c : Cell A (cap A)) : ℝ :=
    if Fintype.card (Free c.val) = 0 then 0
    else if Fintype.card (Free c.val) = 1 then 1 else 1 - (weight A c : ℝ)
  refine ⟨∑ c, slope c, ∑ c, intercept c, Finset.univ.sup (weight A) + 1, ?_⟩
  intro n hn
  have lt (c) : weight A c < n :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := weight A) (Finset.mem_univ c))) hn
  let : ∀ c : Cell A (cap A), Finite {x : Free c.val → ℕ // (∑ i, x i) = n - weight A c} :=
    fun c => GeomStars.stars_finite _ _
  rw [Nat.card_congr (degreeEquiv A n (fun c => (lt c).le)), Nat.card_sigma,
    Nat.cast_sum, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro c _
  have h := bound c
  have hc := lt c
  rcases (show Fintype.card (Free c.val) = 0 ∨ Fintype.card (Free c.val) = 1 ∨
      Fintype.card (Free c.val) = 2 by omega) with he | he | he
  · rw [GeomStars.stars_card_zero _ _ he]
    simp [slope, intercept, he, Nat.ne_of_gt (Nat.sub_pos_of_lt hc)]
  · rw [GeomStars.stars_card_one _ _ he]
    simp [slope, intercept, he]
  · rw [GeomStars.stars_card_two _ _ he]
    simp [slope, intercept, he, Nat.cast_sub hc.le]
    ring

end PieceSlope

open PieceSlope

/-- The slope is intrinsic to the homogeneous quotient. No Hilbert
polynomial data or field extension is required as an input. -/
theorem piece_eventually_linear {K : Type*} [Field K] {d : ℕ}
    (I : Ideal (MvPolynomial (Fin d) K)) [I.IsPrime]
    (hi : I.IsHomogeneous (homogeneousSubmodule (Fin d) K))
    (htr : Algebra.trdeg K (MvPolynomial (Fin d) K ⧸ I) = 2) :
    ∃ D : ℕ, ∃ e : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (Module.finrank K (GeomPencilSpace.piece I n) : ℝ) = (D : ℝ) * n + e := by
  let m : MonomialOrder (Fin d) := MonomialOrder.lex
  obtain ⟨s, hs⟩ := GeomPivot.finite_forbidden K m Finsupp.degree (vector I) (vector_add I)
  let emb := (Finsupp.equivFunOnFinite : (Fin d →₀ ℕ) ≃ (Fin d → ℕ)).toEmbedding
  let A := s.map emb
  have hA (a) : standard K m.toSyn Finsupp.degree (vector I) a ↔ Standard A a := by
    rw [hs]
    constructor
    · intro h b hb
      obtain ⟨c, hc, rfl⟩ := Finset.mem_map.mp hb
      exact h c hc
    · intro h b hb
      exact h (emb b) (Finset.mem_map.mpr ⟨b, hb, rfl⟩)
  obtain ⟨D, e, N, hN⟩ := linear_count A (free_bound I hi htr m A hA)
  refine ⟨D, e, N, ?_⟩
  intro n hn
  have eq : {a : Fin d →₀ ℕ // a.degree = n ∧ standard K m.toSyn Finsupp.degree (vector I) a} ≃
      {a : Fin d → ℕ // Standard A a ∧ (∑ i, a i) = n} := by
    refine Equiv.subtypeEquiv Finsupp.equivFunOnFinite ?_
    intro a
    change a.degree = n ∧ standard K m.toSyn Finsupp.degree (vector I) a ↔
      Standard A a ∧ (∑ i, a i) = n
    rw [hA, Finsupp.degree_eq_sum, and_comm]
  rw [piece_eq, finrank_piece K m.toSyn Finsupp.degree (vector I) n m.toSyn.injective,
    Nat.card_congr eq]
  exact hN n hn

end Q476.Algo
