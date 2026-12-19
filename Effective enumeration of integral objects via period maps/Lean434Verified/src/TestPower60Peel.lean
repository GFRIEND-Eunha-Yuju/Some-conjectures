import TestDiscrepancy56

/-! # Crossing one prime at a time, including coincident jumping numbers

No genericity assumption on the point multiplicities is made. At the chosen
rational time the old coefficient on the selected prime differs from the
unrounded value by exactly one. Other moving coefficients can also be at a
tie; a strict inequality there would require additional justification. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {S : Scheme.{0}} (A : RationalWeilDivisor S) (M : WeilDivisor S)

def window (R : WeilDivisor S) (v : ℚ) : Prop :=
  ∀ F, A F - v * (M F : ℚ) ≤ (R F : ℚ) ∧ (R F : ℚ) ≤ A F - v * (M F : ℚ) + 1

lemma at_start (u : ℚ) : window A M (rounded A M u) u := by
  intro F
  rw [rounded_apply]
  exact ⟨Int.le_ceil _, (Int.ceil_lt_add_one _).le⟩

lemma round_le (hm : ∀ F, 0 ≤ M F) {u v : ℚ} (hu : u ≤ v) (F : PrimeDivisor S) :
    rounded A M v F ≤ rounded A M u F := by
  rw [rounded_apply,rounded_apply]
  exact Int.ceil_mono (sub_le_sub_left (mul_le_mul_of_nonneg_right hu (by exact_mod_cast hm F)) _)

/-- The transition for an arbitrary predicate of actual divisors. It can, in
particular, be applied to the liftability of one specified cohomology class. -/
theorem peel (hm : ∀ F, 0 ≤ M F) {u w : ℚ} (huw : u ≤ w) (P : WeilDivisor S → Prop)
    (ok : P (rounded A M u)) (fail : ¬ P (rounded A M w)) :
    ∃ (R : WeilDivisor S) (E : PrimeDivisor S) (v : ℚ),
      u < v ∧ v ≤ w ∧ 0 < M E ∧ window A M R v ∧
      (R E : ℚ) = A E - v * (M E : ℚ) + 1 ∧
      (∀ F, R F ≤ rounded A M u F) ∧ (∀ F, rounded A M w F ≤ (R - Finsupp.single E (1 : ℤ) : WeilDivisor S) F) ∧
      P R ∧ ¬ P (R - Finsupp.single E 1) := by
  classical
  let D := rounded A M u
  let C := rounded A M w
  let size (R : WeilDivisor S) := ∑ F ∈ M.support, (R F - C F).toNat
  let good (k : ℕ) := ∃ (R : WeilDivisor S) (t : ℚ), size R = k ∧ P R ∧
    u ≤ t ∧ t ≤ w ∧ window A M R t ∧ ∀ F, R F ≤ D F
  have he : ∃ k, good k := ⟨_,D,u,rfl,ok,le_rfl,huw,at_start A M u,fun _ ↦ le_rfl⟩
  obtain ⟨R,t,hsize,hP,_,ht,htR,hD⟩ := Nat.find_spec he
  have hC (F) : C F ≤ R F := (round_le A M hm ht F).trans
    (by rw [rounded_apply]; exact Int.ceil_le.mpr (htR F).1)
  obtain ⟨G,hG⟩ : ∃ G, C G < R G := by
    by_contra! hh
    have eq : R = C := by ext F; exact le_antisymm (hh F) (hC F)
    rw [eq] at hP
    exact fail hP
  have pg : 0 < M G := by
    have h := hD G
    by_contra! hz
    have e := le_antisymm hz (hm G)
    have eq : C G = D G := by simp [C,D,e]
    rw [← eq] at h
    exact hG.not_ge h
  let r (F : PrimeDivisor S) := (A F - (R F : ℚ) + 1) / (M F : ℚ)
  have mem := Finsupp.mem_support_iff.mpr pg.ne'
  obtain ⟨E,mE,least⟩ := M.support.exists_min_image r ⟨G,mem⟩
  have hp (F) (h : F ∈ M.support) : 0 < (M F : ℚ) := by
    exact_mod_cast lt_of_le_of_ne (hm F) (Ne.symm (Finsupp.mem_support_iff.mp h))
  let v := r E
  have tv : t ≤ v := (le_div_iff₀ (hp E mE)).mpr (by linarith [(htR E).2])
  have vw : v ≤ w := by
    refine (least G mem).trans ((div_le_iff₀ (hp G mem)).mpr ?_)
    have cg : A G - w * (M G : ℚ) ≤ (C G : ℚ) := (at_start A M w G).1
    have g : (C G : ℚ) + 1 ≤ (R G : ℚ) := by exact_mod_cast (show C G + 1 ≤ R G by omega)
    linarith
  have e : (R E : ℚ) = A E - v * (M E : ℚ) + 1 := by
    unfold v r
    rw [div_mul_cancel₀ _ (hp E mE).ne']; ring
  have uv : u < v := by
    have a : (R E : ℚ) ≤ D E := by exact_mod_cast hD E
    have b : (D E : ℚ) < A E - u * (M E : ℚ) + 1 := by
      unfold D; rw [rounded_apply]; exact Int.ceil_lt_add_one _
    exact lt_of_mul_lt_mul_right (by linarith : u * (M E : ℚ) < v * (M E : ℚ)) (hp E mE).le
  have win : window A M R v := by
    intro F
    constructor
    · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right tv (by exact_mod_cast hm F)) _).trans (htR F).1
    · by_cases h : M F = 0
      · simpa [h] using (htR F).2
      have m := Finsupp.mem_support_iff.mpr h
      have hv : v * (M F : ℚ) ≤ A F - (R F : ℚ) + 1 := (le_div_iff₀ (hp F m)).mp (least F m)
      linarith
  let Q : WeilDivisor S := R - Finsupp.single E (1 : ℤ)
  have qe : Q E = R E - 1 := by simp [Q]
  have qo (F) (h : E ≠ F) : Q F = R F := by simp [Q,h]
  have wq : window A M Q v := by
    intro F
    by_cases h : E = F
    · subst F; rw [qe,Int.cast_sub,Int.cast_one]; constructor <;> linarith
    · rw [qo F h]; exact win F
  have low (F) : C F ≤ Q F := (round_le A M hm vw F).trans
    (by rw [rounded_apply]; exact Int.ceil_le.mpr (wq F).1)
  have up (F) : Q F ≤ R F := by
    by_cases h : E = F
    · subst F; rw [qe]; omega
    · exact (qo F h).le
  refine ⟨R,E,v,uv,vw,by exact_mod_cast hp E mE,win,e,hD,low,hP,?_⟩
  intro yes
  have bound := Nat.find_min' he (show good (size Q) from
    ⟨Q,v,rfl,yes,uv.le,vw,wq,fun F ↦ (up F).trans (hD F)⟩)
  rw [← hsize] at bound
  apply bound.not_gt
  unfold size
  refine Finset.sum_lt_sum (fun F _ ↦ by have := up F; omega) ?_
  exact ⟨E,mE,by have := low E; omega⟩

#print axioms peel
end Q478.Power60
