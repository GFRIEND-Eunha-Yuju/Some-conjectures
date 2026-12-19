import TestHigher52TopCut

/-! Symmetry, linearity, and the evaluation of the mixed cut on a very ample ray. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {A B : X.Line}

/-- `D` copies of a line on a model of dimension `D`. -/
def selfCut (π : X ⟶ Sp ℂ) (D : ℕ) (A : X.Line) := cutInt π (List.replicate D A)

/-- `d` copies of the first line and one of the second in dimension `d+1`. -/
def mixedCut (π : X ⟶ Sp ℂ) (d : ℕ) (A H : X.Line) :=
  cutInt π (List.replicate d A ++ [H])

theorem hdDiff_perm {ls ls' : List X.Line} (h : ls.Perm ls') (M : X.Line) :
    hdDiff π ls M = hdDiff π ls' M := by
  induction h generalizing M with
  | nil => rfl
  | cons L h ih => rw [hdDiff,hdDiff,ih,ih]
  | swap a b l =>
    simp only [hdDiff]
    rw [div_right_comm M a b]; omega
  | trans _ _ ih ih' => exact (ih M).trans (ih' M)

theorem HasCutInt.leading {ls : List X.Line} {a : ℤ} (ha : A.IsVeryAmple π)
    (h : HasCutInt π (List.replicate d A ++ ls) a) :
    Leading d (fun t : ℤ ↦ hdDiff π ls (A^t)) a := by
  induction d generalizing ls with
  | zero => simpa only [Leading,List.replicate_zero,List.nil_append,mul_one] using h A ha 1
  | succ d ih =>
    rw [List.replicate_succ',List.append_assoc,List.singleton_append] at h
    refine Leading.succ.mpr ((ih h).congr (.of_forall fun t ↦ ?_))
    rw [hdDiff,zpow_sub,zpow_one,← div_eq_mul_inv]

variable [Nonempty X] [IsProjective π] [Smooth π]

theorem cutInt_perm (hp : Numerical.Pure π d) {ls ls' : List X.Line}
    (hl : ls.length = d) (h : ls.Perm ls') : cutInt π ls = cutInt π ls' := by
  refine (cutInt_spec hp hl).unique ?_
  intro T ht M
  filter_upwards [cutInt_spec hp (h.length_eq.symm.trans hl) T ht M] with t h'
  rwa [hdDiff_perm h]

theorem cutInt_mul (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) (L M : X.Line) :
    cutInt π (L*M::ls) = cutInt π (L::ls) + cutInt π (M::ls) := by
  have hv (B : X.Line) := cutInt_spec hp (ls := B::ls) (by simp [hl])
  have e := ((hv (L*M)).remove (hv L)).unique (hv M)
  omega

theorem cutInt_one (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) : cutInt π (1::ls) = 0 := by
  have e := cutInt_mul hp hl 1 1
  rw [one_mul] at e; omega

theorem cutInt_div (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) (L M : X.Line) :
    cutInt π (L/M::ls) = cutInt π (L::ls) - cutInt π (M::ls) := by
  have e := cutInt_mul hp hl (L/M) M
  rw [div_mul_cancel] at e; omega

theorem cutInt_pow (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) (L : X.Line) (k : ℕ) :
    cutInt π (L^k::ls) = (k:ℤ) * cutInt π (L::ls) := by
  induction k with
  | zero => rw [pow_zero,cutInt_one hp hl,Nat.cast_zero,zero_mul]
  | succ k ih => rw [pow_succ,cutInt_mul hp hl,ih,Nat.cast_succ,add_mul,one_mul]

theorem cutInt_zpow (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) (L : X.Line) (k : ℤ) :
    cutInt π (L^k::ls) = k * cutInt π (L::ls) := by
  cases k with
  | ofNat k => exact_mod_cast cutInt_pow hp hl L k
  | negSucc k =>
    rw [zpow_negSucc,← one_div,cutInt_div hp hl,cutInt_one hp hl,cutInt_pow hp hl]
    rw [show Int.negSucc k = -((k+1 : ℕ):ℤ) by omega, neg_mul,zero_sub]

theorem cutInt_restrict (hp : Numerical.Pure π (d+1)) {ls : List X.Line}
    (hl : ls.length = d) {j : Y ⟶ X} [IsClosedImmersion j] [Nonempty Y]
    [IsProjective (j ≫ π)] [Smooth (j ≫ π)] (hy : Numerical.Pure (j ≫ π) d)
    {s : X.Raw} (hc : Cut j A s) :
    cutInt π (A::ls) = cutInt (j ≫ π) (ls.map j.lineMap) := by
  exact (cutInt_spec hp (ls := A::ls) (by simp [hl])).unique
    (HasCutInt.cut hc (cutInt_spec hy (by rwa [List.length_map])))

theorem selfCut_leading (hp : Numerical.Pure π d) (ha : A.IsVeryAmple π) :
    Leading d (fun t : ℤ ↦ hd π (A^t)) (selfCut π d A) := by
  apply HasCutInt.leading (ls := []) ha
  rw [List.append_nil]; exact cutInt_spec hp (List.length_replicate ..)

theorem mixedCut_leading (hp : Numerical.Pure π (d+1)) (ha : A.IsVeryAmple π)
    (H : X.Line) : Leading d (fun t : ℤ ↦ hd π (A^t) - hd π (A^t/H)) (mixedCut π d A H) := by
  apply HasCutInt.leading (ls := [H]) ha
  exact cutInt_spec hp (by simp)

#print axioms cutInt_perm
#print axioms cutInt_zpow
#print axioms cutInt_restrict
#print axioms selfCut_leading
#print axioms mixedCut_leading
end Positive.Active.Deng.Higher52
end
