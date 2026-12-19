import TestHigher52Morse

/-! Top mixed differences of section counts on smooth projective models.  A single
integer works for *every* very ample reference and every fixed twist.  Entries
of the list can be arbitrary lines, not necessarily ample or base point free. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Numerical
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
variable {X Y Z : Scheme.{0}} {π : X ⟶ Sp ℂ} {d : ℕ} {A B T : X.Line}

def hdDiff (π : X ⟶ Sp ℂ) : List X.Line → X.Line → ℤ
  | [], M => hd π M
  | L :: ls, M => hdDiff π ls M - hdDiff π ls (M/L)

def HasCutInt (π : X ⟶ Sp ℂ) (ls : List X.Line) (v : ℤ) : Prop :=
  ∀ T : X.Line, T.IsVeryAmple π → ∀ M : X.Line,
    ∀ᶠ t : ℤ in atTop, hdDiff π ls (T^t*M) = v

/-- Top mixed number. Use `cutInt_spec` in the pure dimension of the model. -/
def cutInt (π : X ⟶ Sp ℂ) (ls : List X.Line) : ℤ := by
  classical
  exact if h : ∃ v, HasCutInt π ls v then h.choose else 0

private theorem split_diff [IsProjective π] (j : Y ⟶ X) [IsClosedImmersion j] [IsOpenImmersion j]
    (i : Z ⟶ X) [IsClosedImmersion i] [IsOpenImmersion i] (hc : Set.range i = (Set.range j)ᶜ)
    (ls : List X.Line) (M : X.Line) :
    hdDiff π ls M = hdDiff (j ≫ π) (ls.map j.lineMap) (j.lineMap M) +
      hdDiff (i ≫ π) (ls.map i.lineMap) (i.lineMap M) := by
  induction ls generalizing M with
  | nil => exact hd_split π j i hc M
  | cons L ls ih =>
    rw [hdDiff, ih, ih, List.map_cons,List.map_cons,map_div,map_div,hdDiff,hdDiff]
    omega

private theorem along_cut [IsProjective π] (ht : T.IsVeryAmple π) {j : Y ⟶ X}
    [IsClosedImmersion j] {s : X.Raw} (hc : Cut j A s) (ls : List X.Line) (M : X.Line) :
    ∀ᶠ t : ℤ in atTop, hdDiff π (A::ls) (T^t*M) =
      hdDiff (j ≫ π) (ls.map j.lineMap) (j.lineMap (T^t*M)) := by
  induction ls generalizing M with
  | nil => exact hc.eventually ht M
  | cons L ls ih =>
    filter_upwards [ih M, ih (M/L)] with t h k
    rw [← mul_div_assoc,map_div] at k
    rw [hdDiff] at h k
    rw [hdDiff,hdDiff,hdDiff,div_right_comm (T^t*M) A L,List.map_cons,hdDiff]
    omega

theorem HasCutInt.cut [IsProjective π] {j : Y ⟶ X} [IsClosedImmersion j]
    {s : X.Raw} (hc : Cut j A s) {ls : List X.Line} {v : ℤ}
    (hv : HasCutInt (j ≫ π) (ls.map j.lineMap) v) : HasCutInt π (A::ls) v := by
  intro T ht M
  filter_upwards [along_cut ht hc ls M, hv _ (ht.pull_immersion j) (j.lineMap M)] with t h k
  rwa [h,map_mul,map_zpow]

theorem HasCutInt.remove {ls : List X.Line} {a b : ℤ}
    (h : HasCutInt π (A*B::ls) a) (k : HasCutInt π (A::ls) b) :
    HasCutInt π (B::ls) (a-b) := by
  intro T ht M
  filter_upwards [h T ht M,k T ht (M/B)] with t h₁ h₂
  rw [← mul_div_assoc,hdDiff] at h₂
  rw [hdDiff,mul_comm A B,← div_div] at h₁
  rw [hdDiff]; omega

private def OnPure (d : ℕ) (X : Scheme.{0}) : Prop :=
  ∀ (π : X ⟶ Sp ℂ) [IsProjective π] [Smooth π], Numerical.Pure π d →
    ∀ ls : List X.Line, ls.length = d → ∃ v, HasCutInt π ls v

private theorem extend_connected [Nonempty X] [TopologicalSpace.NoetherianSpace X]
    (h : ∀ (T : Scheme.{0}) [ConnectedSpace T], OnPure d T) : OnPure d X := by
  refine clopen_induction (OnPure d) h ?_
  intro U Y Z _ _ _ j _ _ i _ _ hc hy hz ρ _ _ hp ls hl
  have := IsProjective.of_isClosedImmersion j
  have := IsProjective.of_isClosedImmersion i
  obtain ⟨a,ha⟩ := hy _ (hp.pull j) (ls.map j.lineMap) (by rwa [List.length_map])
  obtain ⟨b,hb⟩ := hz _ (hp.pull i) (ls.map i.lineMap) (by rwa [List.length_map])
  refine ⟨a+b,fun T ht M ↦ ?_⟩
  filter_upwards [ha _ (ht.pull_immersion j) (j.lineMap M),
    hb _ (ht.pull_immersion i) (i.lineMap M)] with t h k
  rw [split_diff j i hc,map_mul,map_mul,map_zpow,map_zpow,h,k]

private theorem onPure (d : ℕ) (X : Scheme.{0}) [Nonempty X] : OnPure d X := by
  induction d generalizing X with
  | zero =>
    intro π _ _ hp ls hl
    obtain ⟨_,_⟩ := discrete_of_dim π (by rw [hp.dim]; simp)
    refine ⟨hd π 1,fun T ht M ↦ .of_forall fun t ↦ ?_⟩
    rw [List.length_eq_zero_iff.mp hl,hdDiff,hd_discrete,hd_discrete]
  | succ d ih =>
    intro π _ _
    have := IsProjective.isProper π
    have := OAI.NumberTheory.Vojta.isNoetherian_of_finiteType π
    refine extend_connected (d := d+1) ?_ π
    intro U _ ρ _ _ hp ls hl
    have := ρ.isIntegral_of_smooth
    have := IsProjective.isProper ρ
    cases ls with
    | nil => simp at hl
    | cons L ls =>
      have hl' : ls.length = d := Nat.succ.inj hl
      have cut (B : U.Line) (hb : B.IsVeryAmple ρ) : ∃ v, HasCutInt ρ (B::ls) v := by
        obtain ⟨Y,_,j,_,_,_,hy,s,hc⟩ := hyperplane hb hp
        obtain ⟨a,ha⟩ := ih Y _ hy (ls.map j.lineMap) (by rwa [List.length_map])
        exact ⟨a,HasCutInt.cut hc ha⟩
      obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple ρ
      obtain ⟨k,hk,hb⟩ := ((eventually_gt_atTop 0).and
        ((ample_of_very ht).eventually_isVeryAmple_mul L ρ)).exists
      obtain ⟨a,ha⟩ := cut _ hb
      obtain ⟨b,hb⟩ := cut _ (ht.pow hk)
      exact ⟨a-b,ha.remove hb⟩

theorem cutInt_spec [Nonempty X] [IsProjective π] [Smooth π] (hp : Numerical.Pure π d)
    {ls : List X.Line} (hl : ls.length = d) : HasCutInt π ls (cutInt π ls) := by
  have h := onPure d X π hp ls hl
  rw [cutInt,dite_eq_left h]
  exact h.choose_spec

theorem HasCutInt.unique [IsProjective π] {ls : List X.Line} {a b : ℤ}
    (h : HasCutInt π ls a) (k : HasCutInt π ls b) : a = b := by
  obtain ⟨T,ht⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨t,ha,hb⟩ := ((h T ht 1).and (k T ht 1)).exists
  exact ha.symm.trans hb

#print axioms cutInt_spec
#print axioms HasCutInt.unique
end Positive.Active.Deng.Higher52
end
