import TestHigher52PolarCut

/-! A homogeneous perturbation of every entry of the top difference.  The common
very ample factor will cancel *exactly* in the quotient used for Morse. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{0}} {π : X ⟶ Sp ℂ} {d D : ℕ} {A H : X.Line}

theorem leading_raise {f : ℤ → ℤ} {m : ℤ} (h : Leading d f m) : Leading (d+1) f 0 := by
  have e := h.sub (h.shift (-1))
  rw [sub_self] at e
  exact Leading.succ.mpr (e.congr (.of_forall fun t ↦ by rw [sub_eq_add_neg t]))

theorem leading_pow (d : ℕ) : Leading d (fun k : ℤ ↦ k^d) (d.factorial : ℤ) := by
  induction d with
  | zero => rw [Leading]; simp
  | succ d ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    exact (leading_times ih).congr (.of_forall fun t ↦ (pow_succ' t d).symm)

theorem perm_front {α : Type*} (a : α) (bs cs : List α) :
    (a::(bs++cs)).Perm (bs++(a::cs)) := by
  induction bs with
  | nil => exact List.Perm.refl _
  | cons b bs ih => exact (List.Perm.swap b a _).trans (ih.cons b)

variable [Nonempty X] [IsProjective π] [Smooth π]

/-- Mixed expansion for arbitrarily many *different* perturbed entries. -/
theorem leading_perturb (hp : Numerical.Pure π D) (T : X.Line) (xs ls : List X.Line)
    (hl : xs.length + ls.length = D) :
    Leading xs.length (fun k : ℤ ↦ cutInt π (xs.map (fun A ↦ T*A^k) ++ ls))
      ((xs.length.factorial : ℤ) * cutInt π (xs ++ ls)) := by
  induction xs generalizing ls with
  | nil => rw [List.length_nil,Leading]; simp
  | cons A xs ih =>
    simp only [List.length_cons] at hl ⊢
    have hl' (L : X.Line) : xs.length + (L::ls).length = D := by rw [List.length_cons]; omega
    have h₁ := leading_raise (ih (T::ls) (hl' T))
    have h₂ := leading_times (ih (A::ls) (hl' A))
    have hp' : Numerical.Pure π (xs.length + ls.length + 1) := by rwa [show xs.length + ls.length + 1 = D by omega]
    have e := h₁.add h₂
    rw [zero_add,← mul_assoc,← Nat.cast_succ,← Nat.cast_mul,← Nat.factorial_succ] at e
    rw [List.cons_append,cutInt_perm hp (by simp; omega) (perm_front A xs ls)]
    refine e.congr (.of_forall fun k ↦ ?_)
    let bs := xs.map (fun B ↦ T*B^k)
    have hb : (bs++ls).length = xs.length+ls.length := by simp [bs]
    change cutInt π (bs++(T::ls)) + k * cutInt π (bs++(A::ls)) = cutInt π ((T*A^k)::(bs++ls))
    rw [cutInt_mul hp' hb,cutInt_zpow hp' hb,
      cutInt_perm hp (by rw [List.length_cons,hb]; omega) (perm_front T bs ls),
      cutInt_perm hp (by rw [List.length_cons,hb]; omega) (perm_front A bs ls)]

theorem leading_selfCut (hp : Numerical.Pure π D) (T A : X.Line) :
    Leading D (fun k : ℤ ↦ selfCut π D (T*A^k)) ((D.factorial:ℤ)*selfCut π D A) := by
  simpa [selfCut] using leading_perturb hp T (List.replicate D A) [] (by simp)

theorem leading_mixedCut (hp : Numerical.Pure π (d+1)) (T A H : X.Line) :
    Leading (d+1) (fun k : ℤ ↦ mixedCut π d (T*A^k) (T*H^k))
      (((d+1).factorial:ℤ)*mixedCut π d A H) := by
  simpa [mixedCut] using leading_perturb hp T (List.replicate d A ++ [H]) [] (by simp)

/-- The strict margin survives a common high-power perturbation, with the full
    homogeneous scaling on the left. -/
theorem morse_gap (hp : Numerical.Pure π (d+1)) (T : X.Line) {b u : ℤ}
    (hu : u < b*(selfCut π (d+1) A - (d+1 : ℤ)*mixedCut π d A H)) :
    ∀ᶠ k : ℤ in atTop, u*k^(d+1) < b*(selfCut π (d+1) (T*A^k) -
      (d+1 : ℤ)*mixedCut π d (T*A^k) (T*H^k)) := by
  have h := (((leading_selfCut hp T A).sub ((leading_mixedCut hp T A H).mul (d+1 : ℤ))).mul b).sub
    ((leading_pow (d+1)).mul u)
  have ht : 0 < ((d+1).factorial:ℤ) := by exact_mod_cast Nat.factorial_pos (d+1)
  have hi := mul_pos ht (sub_pos.mpr hu)
  have he := h.eventually_pos (by convert hi using 1; ring)
  filter_upwards [he] with t hh using sub_pos.mp hh

/-- A numerical mixed inequality for two *globally generated* lines suffices
for bigness. No fixed very ample reference is needed in the statement. -/
theorem big_div_generated [IsIntegral X] (hp : Numerical.Pure π (d+1))
    (ha : A.GloballyGenerated) (hh : H.GloballyGenerated)
    (hlt : (d+1 : ℤ)*mixedCut π d A H < selfCut π (d+1) A) : Big (A/H) := by
  have := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple π
  have he := morse_gap (A := A) (H := H) hp T (u := 0) (b := 1)
    (by rw [one_mul]; exact sub_pos.mpr hlt)
  obtain ⟨k,hk,hu⟩ := ((eventually_gt_atTop 0).and he).exists
  rw [zero_mul,one_mul,← Int.toNat_of_nonneg hk.le,zpow_natCast,zpow_natCast] at hu
  have h₁ := ht.mul_globallyGenerated (ha.pow k.toNat)
  have h₂ := ht.mul_globallyGenerated (hh.pow k.toNat)
  have hb := big_div_of_leading hp h₁ h₂ (selfCut_leading hp h₁)
    (mixedCut_leading hp h₁ _) (sub_pos.mp hu)
  rw [mul_div_mul_left_eq_div,← div_pow] at hb
  exact hb.of_pow (by omega)

#print axioms leading_perturb
#print axioms morse_gap
#print axioms big_div_generated
end Positive.Active.Deng.Higher52
end
