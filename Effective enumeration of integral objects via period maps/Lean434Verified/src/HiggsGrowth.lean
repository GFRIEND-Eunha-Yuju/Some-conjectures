import HiggsMinor
import OAI.NumberTheory.Vojta.Geometry.Numerical.PositiveFunctionals
import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalFunctions
import OAI.NumberTheory.Vojta.Geometry.Numerical.RestrictionInequalities
import OAI.NumberTheory.Vojta.Geometry.Numerical.RationalEffectivity
import OAI.NumberTheory.Vojta.Geometry.Numerical.CurveDegree

/-! # Producing Higgs determinant sections by growth and numerical positivity

We compare *untwisted* spaces of sections with their restrictions to one
Cartier divisor. The divisor can be reducible or nonreduced. No section
of the desired difference line is part of the input.
-/
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Q478.Cover Q478.Cover.BoundaryInertia Filter
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection
namespace Higgs

/-- Compare two finite dimensional spaces filtered by vanishing at points.
Each point has its own multiplier, injective on that evaluation quotient.
All multipliers preserve vanishing at the other points. -/
private theorem compare_eval {ι : Type} {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ V] [Module.Finite ℂ W]
    (P : ι → Submodule ℂ V) (Q : ι → Submodule ℂ W) (f : ι → V →ₗ[ℂ] W)
    (sep : ∀ v, (∀ i, v ∈ P i) → v = 0)
    (compat : ∀ i j v, v ∈ P j → f i v ∈ Q j)
    (reflect : ∀ i v, f i v ∈ Q i → v ∈ P i)
    (n : ℕ) (hn : finrank ℂ V ≤ n) : finrank ℂ V ≤ finrank ℂ W := by
  induction n generalizing V W with
  | zero => omega
  | succ n ih =>
    by_cases h : ∀ i, P i = ⊤
    · have hz : (⊤ : Submodule ℂ V) = ⊥ := by
        apply eq_bot_iff.mpr
        intro v _
        exact sep v (fun i => by rw [h i]; exact Submodule.mem_top)
      rw [← finrank_top ℂ V, hz, finrank_bot]
      exact Nat.zero_le _
    obtain ⟨i,hi⟩ := not_forall.mp h
    let g := (Q i).mkQ.comp (f i)
    have ek : LinearMap.ker g = P i := by
      ext v
      rw [LinearMap.mem_ker, show g v = (Q i).mkQ (f i v) from rfl, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨reflect i v,compat i i v⟩
    let f' (j : ι) : P i →ₗ[ℂ] Q i :=
      ((f j).comp (P i).subtype).codRestrict (Q i) (fun v => compat j i v v.property)
    have h' : finrank ℂ (P i) ≤ finrank ℂ (Q i) := by
      refine ih (fun j => (P j).comap (P i).subtype) (fun j => (Q j).comap (Q i).subtype)
        f' (fun v hv => Subtype.ext (sep v hv)) (fun a b v hv => compat a b v hv)
        (fun a v hv => reflect a v hv) ?_
      exact Nat.le_of_lt_succ ((Submodule.finrank_lt hi).trans_le hn)
    have ht := g.finrank_range_add_finrank_ker
    rw [ek] at ht
    rw [← ht, ← (Q i).finrank_quotient_add_finrank]
    exact Nat.add_le_add (Submodule.finrank_le _) h'

variable {Z T : Scheme.{0}} (π : Z ⟶ Sp ℂ) {L K : Z.Line}

private def vanishing (L : Z.Line) (x : Z) : Submodule ℂ (Numerical.S π L.toMod) where
  carrier := {s | s.app x () = 0}
  zero_mem' := rfl
  add_mem' := by
    intro s t hs ht
    change s.app x () + t.app x () = 0
    exact congrArg₂ (· + ·) hs ht |>.trans (zero_add _)
  smul_mem' := by
    intro c s hs
    change (π.spSections c x ()) • s.app x () = 0
    change s.app x () = 0 at hs
    rw [hs, smul_zero]

/-- Monotonicity of h⁰ for a globally generated factor, on an arbitrary
projective scheme. In particular the hyperplane need not be integral. -/
theorem hd_mul_generated [IsProjective π] (L : Z.Line) (hk : K.GloballyGenerated) :
    hd π L ≤ hd π (L * K) := by
  have := finite_S π L.fp
  have := finite_S π (L * K).fp
  choose s hs hu using hk
  have hr (x : Z) : (L⁻¹ * (L * K)).Reg (s x) := by rw [inv_mul_cancel_left]; exact hs x
  let u (x : Z) : L.toMod.Hom (L*K).toMod := ModSh.homOfLine (s x) (fun y _ => hr x y)
  let f (x : Z) : Numerical.S π L.toMod →ₗ[ℂ] Numerical.S π (L*K).toMod :=
    { toFun := (u x).sections
      map_add' := map_add _
      map_smul' := fun c t => (u x).sections.map_smul (π.spSections c) t }
  apply Int.ofNat_le.mpr
  refine compare_eval (vanishing π L) (vanishing π (L*K)) f ?_ ?_ ?_ _ le_rfl
  · intro v h
    apply Sheets.Hom.ext
    exact funext fun x => funext fun _ => h x
  · intro i j v hv
    let a : Z.Os j := v.app j ()
    change a = 0 at hv
    change a * s i j = 0
    rw [hv,zero_mul]
  · intro i v hv
    let a : Z.Os i := v.app i ()
    change a * s i i = 0 at hv
    change a = 0
    exact (hu i).mul_right_cancel (hv.trans (zero_mul _).symm)

section Restriction
variable [IsProjective π] {j : T ⟶ Z} [IsClosedImmersion j] {s : Z.Raw}

/-- Each successive vanishing condition costs at most the dimension on
one fixed divisor, for every nonnegative order, including order zero. -/
theorem hd_loss (hc : Cut j K s) (hk : K.GloballyGenerated) (L : Z.Line) (b : ℕ) :
    hd π L - hd π (L / K ^ b) ≤ (b : ℤ) * hd (j ≫ π) (j.lineMap L) := by
  have := IsProjective.of_isClosedImmersion j
  induction b with
  | zero => simp
  | succ b ih =>
    have h := (hc.restriction π (L / K ^ b)).2.1
    have hm := hd_mul_generated (j ≫ π) (j.lineMap (L / K ^ b)) ((hk.pow b).pull j)
    rw [← map_mul, div_mul_cancel] at hm
    rw [pow_succ, div_mul_eq_div_div, Nat.cast_succ, add_mul, one_mul]
    exact (sub_add_sub_cancel _ (hd π (L / K ^ b)) _).ge.trans (add_le_add ih (h.trans hm))

/-- A single comparison of untwisted section dimensions constructs maps
in arbitrarily high degree into the determinant of the contraction source. -/
theorem Grading.TwistedSections.of_restriction [IsIntegral Z] {M V : ModSh.{0,0,0} Z.𝒪}
    {C : Grading M V} (hc : Cut j K s) (hk : K.GloballyGenerated)
    {a b l : ℕ} (ha : 0 < a) (hb : 0 < b) (hl : a ≤ l * b)
    (hg : (b : ℤ) * hd (j ≫ π) (j.lineMap (C.weight ^ a)) < hd π (C.weight ^ a)) :
    C.TwistedSections K l := by
  have ht := hd_loss π hc hk (C.weight ^ a) b
  have he : Eff (C.weight ^ a / K ^ b) := (eff_iff_hd π).mpr (by omega)
  apply Grading.TwistedSections.of_qEff _ ha hb hl
  rw [div_eq_mul_inv] at he ⊢
  exact (((C.detLine.pow a).mul (.refl _)).eff_iff.mpr he).qEff

end Restriction

section Curves
variable [IsProjective π] [IsIntegral Z] (hZ : topologicalKrullDim Z = 1)
include π hZ

/-- On a projective integral curve a single line works as an effectivity
threshold for all line bundles. Compare an arbitrary line with a sufficiently
high power of a fixed very ample line, using the length of a zero divisor. -/
theorem curve_threshold : ∃ T : Z.Line, ∀ L : Z.Line, degree T ≤ degree L → Eff L := by
  have : IsProper π := IsProjective.isProper π
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨A,ha⟩ := IsProjective.exists_isVeryAmple π
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_degree π hZ ha 1 A)
  let N := k.toNat
  have stab (m : ℕ) (hm : N ≤ m) :
      hd π (A ^ m) - degree (A ^ m) = hd π (A ^ N) - degree (A ^ N) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hh := hk (m : ℤ) (by dsimp [N] at hm; omega)
      rw [zpow_natCast, mul_one] at hh
      rw [pow_succ, degree_mul π hZ]
      omega
  refine ⟨A ^ N,fun L hl => ?_⟩
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop N).and
    ((ample_of_very ha).big.eventually_eff_div L)).exists
  obtain ⟨s,hs,x,hx⟩ := he
  have hn : s ≠ 0 := fun e => hx.ne_zero (congrFun e x)
  obtain ⟨T,j,hj,hc⟩ := exists_cut_of_ne hs hn
  have hr := (hc.restriction π (A ^ m)).2.1
  rw [div_div_cancel, hc.hd_eq_zeros π hZ.le, ← degree_eq_zeros π hZ hs hn] at hr
  have hd := degree_mul π hZ (A ^ m / L) L
  rw [div_mul_cancel] at hd
  have ht := (eff_iff_hd π).mp (ha.globallyGenerated.eff.pow N)
  have := stab m hm
  exact (eff_iff_hd π).mpr (by omega)

theorem curve_degree_pow (L : Z.Line) (m : ℕ) : degree (L ^ m) = (m : ℤ) * degree L := by
  induction m with
  | zero =>
    have h := degree_mul π hZ L 1
    rw [mul_one] at h
    rw [pow_zero, Nat.cast_zero, zero_mul]
    omega
  | succ m ih => rw [pow_succ, degree_mul π hZ, ih, Nat.cast_succ, add_mul, one_mul]

/-- On curves degree comparison alone suffices, even on the boundary.
The same auxiliary line works at every degree, without a torsion condition. -/
theorem Grading.TwistedSections.of_curve_degree {M V : ModSh.{0,0,0} Z.𝒪}
    {C : Grading M V} {l : ℕ} (hl : 0 < l)
    (hd : degree K ≤ (l : ℤ) * degree C.weight) : C.TwistedSections K l := by
  obtain ⟨T,hT⟩ := curve_threshold π hZ
  refine ⟨T,0,fun r => ⟨l * (r+1),r+1,Nat.mul_pos hl (Nat.succ_pos _),Nat.le_succ _,
    by simp,hom_of_eff (hT _ ?_)⟩⟩
  have h := degree_mul π hZ (T * C.source.detLine ^ (l * (r+1)) / K ^ (r+1)) (K ^ (r+1))
  rw [div_mul_cancel, degree_mul π hZ, curve_degree_pow π hZ, curve_degree_pow π hZ,
    degree_congr π hZ C.detLine, Nat.cast_mul] at h
  have h' := mul_le_mul_of_nonneg_left hd (Int.natCast_nonneg (r+1))
  rw [← mul_assoc, mul_comm _ (l : ℤ)] at h'
  omega

end Curves

section Numerical
variable {W B : Z.Line} {l : ℕ}

/-- The source and kernel costs are tested together against the same
normalized functional. Neither term has an individual sign constraint. -/
def Balance (W B K : Z.Line) (l : ℕ) : Prop :=
  ∀ F : NOne Z →ₗ[ℝ] ℝ, F (numClass K) = 1 →
    (∀ z ∈ pseudoeffective Z, 0 ≤ F z) →
    1 ≤ (l : ℝ) * (F (numClass W) - F (numClass B))

variable [IsProjective π]
include π

omit π [IsProjective π] in
private theorem eff_nonneg {F : NOne Z →ₗ[ℝ] ℝ}
    (hf : ∀ z ∈ pseudoeffective Z, 0 ≤ F z) (he : Eff L) : 0 ≤ F (numClass L) := by
  simpa only [one_smul] using hf _ (mem_of_eff_smul L he 1 zero_le_one)

/-- The perturbation definition controls every linear functional that is
nonnegative on effective classes, including at the boundary of the cone. -/
theorem approx_nonneg {F : NOne Z →ₗ[ℝ] ℝ} (hf : ∀ z ∈ pseudoeffective Z, 0 ≤ F z)
    (hk : Big K) (h : Approximable L) : 0 ≤ F (numClass L) := by
  by_contra! hneg
  obtain ⟨s,hs⟩ := exists_lt_nsmul (neg_pos.mpr hneg) (F (numClass K))
  rw [smul_neg, nsmul_eq_mul] at hs
  obtain ⟨t,ht,m,hm,he⟩ := h K hk s
  have hh := eff_nonneg hf he
  rw [numClass_pow π, numClass_mul π, numClass_pow π, numClass_pow π,
    map_nsmul, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hh
  have h₁ : 1 < (t : ℝ) := by exact_mod_cast ht
  have h₂ : 0 < (m : ℝ) := by exact_mod_cast hm
  have h₃ := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) s) hneg.le
  have h₄ := mul_le_mul_of_nonpos_right h₁.le h₃
  rw [one_mul] at h₄
  exact hh.not_gt (mul_neg_of_pos_of_neg h₂ (by linarith))

/-- Separate weight positivity and nonpositive kernel cost imply the joint test. -/
theorem Balance.of_separate (hk : Big K) (hw : Approximable (W ^ l / K))
    (hb : Approximable B⁻¹) : Balance W B K l := by
  intro F hF hf
  have h₁ := approx_nonneg π hf hk hw
  rw [numClass_div π, numClass_pow π, map_sub, map_nsmul, nsmul_eq_mul, hF] at h₁
  have h₂ := approx_nonneg π hf hk hb
  rw [← one_div, numClass_div π, numClass_one π, map_sub, map_zero] at h₂
  rw [mul_sub]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) h₂]

variable [IsIntegral Z]

/-- A strict separation at the level of line inputs on every nontrivial
projective integral model. Positive kernel cost is genuinely allowed. -/
theorem Balance.strict [Nontrivial Z] (hk : Big K) :
    Balance (K ^ 2) K K 1 ∧ ¬ Approximable K⁻¹ := by
  constructor
  · intro F hF _
    rw [numClass_pow π, map_nsmul, hF, nsmul_eq_mul]
    norm_num
  · intro h
    have h' := h.big_mul_pow hk 1
    rw [pow_one, mul_inv_cancel] at h'
    have : IsProper π := IsProjective.isProper π
    exact not_big_one π h'

/-- An effective residual divisor transfers the joint estimate to actual
bigness. One step in the exponent suffices independently of the model. -/
theorem Balance.big_of_residual [Smooth π] (h : Balance W B K l) (hk : Big K)
    (he : Eff (B * (L / W))) : Big (L ^ (l+1) / K) := by
  cases subsingleton_or_nontrivial Z with
  | inl hZ => exact big_of_subsingleton _
  | inr hZ =>
    by_contra hn
    obtain ⟨F,hF,hn,hf⟩ := Numerical.separator π hk hn
    have hw := h F hF hf
    have hr := eff_nonneg hf he
    rw [numClass_mul π, numClass_div π, map_add, map_sub] at hr
    rw [numClass_div π, numClass_pow π, map_sub, map_nsmul, nsmul_eq_mul, hF,
      Nat.cast_succ, add_mul, one_mul] at hn
    have hL : 1 ≤ (l : ℝ) * F (numClass L) :=
      hw.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have hle : F (numClass L) ≤ 0 := by linarith
    have hzero : (l : ℝ) * F (numClass L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
    exact hzero.not_gt (one_pos.trans_le hL)

end Numerical
end Higgs
end Positive.Active
#print axioms Positive.Active.Higgs.Grading.TwistedSections.of_curve_degree
#print axioms Positive.Active.Higgs.Balance.of_separate
#print axioms Positive.Active.Higgs.Balance.strict
#print axioms Positive.Active.Higgs.Balance.big_of_residual
#print axioms Positive.Active.Higgs.hd_loss
#print axioms Positive.Active.Higgs.Grading.TwistedSections.of_restriction
end
