import DengHiggsIteration
import HiggsCoordinates
import DeepRegularSearch

/-! # Deng, Theorem 6.1, Step 3: positivity on the outgoing kernels

The tests below are a sheaf-theoretic input on the dual of a *single*
outgoing kernel. They do not follow just from a bound on the determinant
of the joint contraction kernel. We evaluate them on twisted sections,
including sections of singular kernels. No local frames of a kernel are used.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
namespace Positive.Active.Deng
open Higgs
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} [IsIntegral X] {K M E F : ModSh.{0,0,0} X.𝒪}
  {H L T J : X.Line} {d k : ℕ}
local notation "η" => genericPoint X

/-- The diagonal tests needed from generic generation of twisted symmetric
powers of the dual. The form and the denominator may depend on the vector.
This is an input, not a proof of the weak positivity theorem for Hodge kernels. -/
def DualTests (K : ModSh.{0,0,0} X.𝒪) : Prop :=
  ∀ v : K η, v ≠ 0 → ∀ A : X.Line, Big A → ∀ s : ℕ, 0 < s →
    ∃ b : ℕ, 0 < b ∧ ∃ φ : ModSh.Multi (fun _ : Fin (s*b) => K) (A^b).toMod,
      φ η (fun _ => v) ≠ 0

/-- Use a section of L/T to enlarge the target of a multilinear test. -/
private def scaleTest (φ : ModSh.Multi (fun _ : Fin d => K) T.toMod)
    (a : X.Raw) (ha : (L / T).Reg a) : ModSh.Multi (fun _ : Fin d => K) L.toMod where
  stalk x := (show X.𝒪 x from a x) •
    (show MultilinearMap (X.𝒪 x) (fun _ : Fin d => K x) (X.𝒪 x) from φ x)
  good := by
    refine Sheets.map_of_regAt fun x v hv => ?_
    have hr := (ha x).mul (LineBundle.toMod_regAt.mp (φ.regAt (ModSh.regAt_pi_iff.mp hv)))
    rw [div_mul_cancel] at hr
    exact LineBundle.toMod_regAt.mpr hr

/-- Generic generation input in polynomial coordinates: for a *single*
auxiliary twist T the diagonal polynomials of global forms span all pure
powers of generic linear functionals. Evaluation at v picks a global form
nonzero on v. A section of A^n/T then changes the auxiliary twist to any
big A, at the cost of replacing the slope s by s*n. -/
theorem dualTests_of_generic_powers [CompactSpace X] [QuasiSeparatedSpace X] (T : X.Line)
    (h : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧ ∀ f : Dual (X.𝒪 η) (K η),
      (fun v => (f v) ^ (s*b)) ∈ Submodule.span (X.𝒪 η)
        (Set.range fun φ : ModSh.Multi (fun _ : Fin (s*b) => K) (T^b).toMod =>
          fun v : K η => (show X.𝒪 η from φ η (fun _ => v)))) : DualTests K := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  intro v hv A hA s hs
  obtain ⟨n,hn,he⟩ := hA.exists_eff_div T
  obtain ⟨b,hb,hgen⟩ := h (s*n) (Nat.mul_pos hs hn)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_ne_zero (X.𝒪 η) hv
  obtain ⟨φ,hφ⟩ : ∃ φ : ModSh.Multi (fun _ : Fin (s*n*b) => K) (T^b).toMod,
      φ η (fun _ => v) ≠ 0 := by
    by_contra! hz
    let ev : (K η → X.𝒪 η) →ₗ[X.𝒪 η] X.𝒪 η := LinearMap.proj v
    apply pow_ne_zero (s*n*b) hf
    change (fun w => (f w) ^ (s*n*b)) ∈ LinearMap.ker ev
    refine (Submodule.span_le.mpr ?_) (hgen f)
    rintro _ ⟨ψ,rfl⟩
    exact hz ψ
  have he' : Eff (A ^ (n*b) / T ^ b) := by rw [pow_mul, ← div_pow]; exact he.pow b
  obtain ⟨a,ha,hne⟩ := eff_iff_atGen.mp he'
  refine ⟨n*b,Nat.mul_pos hn hb,?_⟩
  let P (d : ℕ) := ∃ ψ : ModSh.Multi (fun _ : Fin d => K) (A^(n*b)).toMod,
    ψ η (fun _ => v) ≠ 0
  change P (s*(n*b))
  rw [← Nat.mul_assoc]
  refine ⟨scaleTest φ a ha,?_⟩
  change X.atGen a * (show X.Fn from φ η (fun _ => v)) ≠ 0
  exact mul_ne_zero hne hφ

/-- Clear the denominator of a line-valued functional before taking its
power. In particular this construction is global, not just over the field. -/
private def testProduct (f : K.Hom L.toMod) (a : X.Raw) (ha : (T / L ^ d).Reg a) :
    ModSh.Multi (fun _ : Fin d => K) T.toMod where
  stalk x := (MultilinearMap.mkPiRing (X.𝒪 x) (Fin d) (show X.𝒪 x from a x)).compLinearMap
    (fun _ => f x)
  good := by
    refine Sheets.map_of_regAt fun x v hv => ?_
    have hp := LineBundle.regAt_prod (I := Finset.univ) (N := fun _ : Fin d => L)
      (f := fun i => (show X.Raw from fun y => f y (v y i))) (fun i _ =>
        LineBundle.toMod_regAt.mp (f.regAt (ModSh.regAt_pi_iff.mp hv i)))
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hp
    have h := hp.mul (ha x)
    rw [mul_comm (L ^ d), div_mul_cancel] at h
    apply LineBundle.toMod_regAt.mpr
    convert h using 1
    funext y
    change (∏ i, (show X.Os y from f y (v y i))) * a y = _
    rw [Pi.mul_apply, Finset.prod_apply]

/-- One sufficient, stronger input already available in `HiggsCoordinates`.
No common target line for different vectors is required. -/
theorem dualTests_of_lineSeparated (h : LineSeparated K) : DualTests K := by
  intro v hv A hA s _
  obtain ⟨L,hL,f,hf⟩ := h v hv
  have hq : QEff (A / L ^ s) := by
    rw [div_eq_mul_inv, ← inv_pow]
    exact (hL.big_mul_pow hA s).qEff
  obtain ⟨b,hb,he⟩ := hq
  rw [div_pow, ← pow_mul] at he
  obtain ⟨a,ha,hne⟩ := eff_iff_atGen.mp he
  refine ⟨b,hb,testProduct f a ha,?_⟩
  change (∏ _i : Fin (s*b), (show X.Os η from f η v)) * a η ≠ 0
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => hf) hne

omit [IsIntegral X] in
/-- Evaluating a regular d-linear form on the same L-twisted section d
times gives a section of `L ^ d * T`. Only L needs a local frame. -/
private theorem reg_diagonal (φ : ModSh.Multi (fun _ : Fin d => K) T.toMod)
    {v : K.Raw} (hv : K.TwRegOn L Set.univ v) :
    (L ^ d * T).Reg (fun y => φ y (fun _ => v y)) := by
  intro x
  obtain ⟨u,hu⟩ := L.exists_frame' x
  have hp : (L ^ d).RegAt x (u ^ d).val := by
    rw [Units.val_pow_eq_pow_val]
    exact hu.pow d
  rw [hp.line_mul_iff, ← inv_pow, Units.val_pow_eq_pow_val]
  have hr := LineBundle.toMod_regAt.mp (φ.regAt (fun _ => hu.tw_iff.mp (hv (Set.mem_univ x))))
  refine (congrArg (T.RegAt x) ?_).mp hr
  funext y
  rw [Pi.mul_apply, Pi.pow_apply]
  have he := (φ y).map_smul_univ (fun _ => (u⁻¹).val y) (fun _ => v y)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  exact he

/-- A nonzero section of K twisted by L forces approximability of L, not
merely a bound on its product with the determinant of K. -/
theorem DualTests.approx_of_section (h : DualTests K) {v : K.Raw}
    (hv : K.TwRegOn L Set.univ v) (hn : v η ≠ 0) : Approximable L := by
  intro A hA s
  refine ⟨2,by decide,?_⟩
  by_cases hs : s = 0
  · simpa [hs] using hA.qEff
  obtain ⟨b,hb,φ,hφ⟩ := h (v η) hn A hA (s*2) (by omega)
  refine ⟨b,hb,?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc, mul_comm]
  exact eff_iff_atGen.mpr ⟨_,reg_diagonal φ hv,hφ⟩

/-- A nonzero map to a vector bundle is nonzero at the generic point,
even if its domain is singular. -/
private theorem generic_ne (f : K.Hom E) (hE : E.VB) (hf : f ≠ 0) :
    ∃ v : K η, f η v ≠ 0 := by
  by_contra! hz
  apply hf
  apply ModSh.Hom.ext
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨s,hs,he⟩ := K.exists_regAt v
  rw [← he]
  exact (hE x).eq_of_generic (f.regAt hs) (E.regAt_zero x) (hz (s η))

/-- Deng's exclusion of order zero. An inclusion into the initial kernel
would give a section with twist H⁻¹, hence would make the trivial line big. -/
theorem not_in_kernel [Nontrivial X] (π : X ⟶ Sp ℂ) [IsProper π]
    (i : H.toMod.Hom E) (hi : i ≠ 0) (hE : E.VB) (hH : Big H)
    (θ : E.Hom F) (h : DualTests θ.ker.mod) : ¬ i.range ≤ θ.ker := by
  intro hr
  let u := i.codRestrict θ.ker (fun x v => hr x ⟨v,rfl⟩)
  obtain ⟨v,hv⟩ := generic_ne i hE hi
  have hn : ModSh.lineCoeff u η ≠ 0 := by
    intro hz
    have he : u η v = 0 := by rw [← ModSh.lineCoeff_apply, hz, smul_zero]
    exact hv (congrArg Subtype.val he)
  have ha := h.approx_of_section (ModSh.twRegOn_lineCoeff u) hn
  apply not_big_one π
  simpa only [pow_one, mul_inv_cancel] using ha.big_mul_pow hH 1

/-- The maximal iterate has positive order, and its outgoing-kernel factor
is itself nonzero. No nonvanishing hypothesis on the first arrow is needed. -/
theorem Chain.positive_factor [Nontrivial X] (π : X ⟶ Sp ℂ) [IsProper π]
    (C : Chain M E) (i : H.toMod.Hom E) (hi : i ≠ 0) (hE : E.VB) (hM : M.VB)
    (hH : Big H) (h : DualTests (C.θ 0).ker.mod) :
    ∃ k, 0 < k ∧ k ≤ C.p₀ ∧ C.κ i k ≠ 0 ∧ (∀ j, k < j → C.κ i j = 0) ∧
      ∃ v : H.toMod.Hom ((C.θ k).ker.mod.tensor (power M k)), v ≠ 0 ∧
        ((C.θ k).ker.subtype.tensor (.id (power M k))).comp v = C.κ i k := by
  obtain ⟨k,hk,hn,hmax⟩ := C.exists_max i hi
  have hz := hmax (k+1) (Nat.lt_succ_self k)
  have hpos : 0 < k := Nat.pos_of_ne_zero fun he =>
    not_in_kernel π i hi hE hH (C.θ 0) h ((C.zero_iff i hn hz).mp he)
  obtain ⟨v,hv⟩ := C.last_factor i hM hz
  refine ⟨k,hpos,hk,hn,hmax,v,?_,hv⟩
  intro he
  apply hn
  rw [← hv,he]
  apply ModSh.Hom.ext
  funext x
  simp

/-! ## Contracting a tensor without assuming that it is decomposable -/
section Linear
variable {R V W : Type} [Field R] [AddCommGroup V] [AddCommGroup W]
  [Module R V] [Module R W]

private def cut (f : W →ₗ[R] R) : V ⊗[R] W →ₗ[R] V :=
  ((TensorProduct.lid R V).toLinearMap.comp (TensorProduct.map f LinearMap.id)).comp
    (TensorProduct.comm R V W).toLinearMap

private theorem cut_tmul (f : W →ₗ[R] R) (x : V) (y : W) :
    cut f (x ⊗ₜ[R] y) = f y • x := by simp [cut]

/-- A nonzero tensor has a nonzero slice. Any functional detecting this
slice gives a nonzero contraction of the original tensor. Only the slice
uses a vector-space basis, never a global frame of either sheaf. -/
private theorem exists_slice (z : V ⊗[R] W) (hz : z ≠ 0) :
    ∃ y : W, y ≠ 0 ∧ ∀ f : W →ₗ[R] R, f y ≠ 0 → cut f z ≠ 0 := by
  let b := Module.Free.chooseBasis R V
  let c := Module.Free.chooseBasis R W
  let left (g : V →ₗ[R] R) := (TensorProduct.lid R W).toLinearMap.comp
    (TensorProduct.map g LinearMap.id)
  have hm : ∃ g : V →ₗ[R] R, left g z ≠ 0 := by
    by_contra! h
    apply hz
    apply (b.tensorProduct c).repr.injective
    rw [map_zero]
    ext ⟨i,j⟩
    have he (t : V ⊗[R] W) : (b.tensorProduct c).repr t (i,j) = c.repr (left (b.coord i) t) j := by
      induction t using TensorProduct.inductionOn with
      | add x y hx hy => simp [hx,hy]
      | tmul x y => simp [left, Basis.coord_apply, mul_comm]
    rw [he,h,map_zero]
    rfl
  obtain ⟨g,hg⟩ := hm
  refine ⟨_,hg,fun f hf h => hf ?_⟩
  have he (t : V ⊗[R] W) : f (left g t) = g (cut f t) := by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => simp [hx,hy]
    | tmul x y => simp [left, cut_tmul, mul_comm]
  rw [he,h,map_zero]
end Linear

/-- A sufficient condition on the differential sheaf, independent of H,
the grading and k. Each nonzero generic vector is detected by a quotient
line map whose complementary line in J is approximable. Automatic for
`M ≃ J`; an additional hypothesis in higher rank, not Campana--Păun. -/
def LineTests (M : ModSh.{0,0,0} X.𝒪) (J : X.Line) : Prop :=
  ∀ v : M η, v ≠ 0 → ∃ L : X.Line, Approximable (J / L) ∧
    ∃ f : M.Hom L.toMod, f η v ≠ 0

omit [IsIntegral X] in
private def projectRight (K : ModSh.{0,0,0} X.𝒪) (f : M.Hom L.toMod) :
    (K.tensor M).Hom (K.twist L) :=
  ((K.tensorTwist L).toHom.comp (f.tensor (.id K))).comp (K.tensorComm M).toHom

theorem LineTests.of_equiv (e : M.Equiv J.toMod) : LineTests M J := by
  intro v hv
  refine ⟨J,by rw [div_self']; exact approximable_of_qEff qEff_one,e.toHom,?_⟩
  exact fun h => hv ((e η).injective (h.trans (map_zero (e η)).symm))

private theorem LineTests.project (h : LineTests M J) {z : (K.tensor M) η} (hz : z ≠ 0) :
    ∃ L : X.Line, Approximable (J / L) ∧ ∃ f : M.Hom L.toMod,
      projectRight K f η z ≠ 0 := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨y,hy,hz'⟩ := exists_slice (R := X.𝒪 η) (V := K η) (W := M η) z hz
  obtain ⟨L,hL,f,hf⟩ := h y hy
  exact ⟨L,hL,f,hz' (f η) hf⟩

/-- Separation is preserved by tensoring, including for sums of pure tensors. -/
theorem LineTests.tensor (hE : LineTests E J) (hM : LineTests M T) :
    LineTests (E.tensor M) (J * T) := by
  intro z hz
  obtain ⟨L,hL,f,hf⟩ := hM.project (K := E) hz
  obtain ⟨B,hB,g,hg⟩ := hE (projectRight E f η z) hf
  refine ⟨L * B,?_,(g.twist L).comp (projectRight E f),hg⟩
  rw [mul_comm L B, mul_div_mul_comm]
  exact approx_mul hB hL

theorem LineTests.powers (hM : LineTests M J) (k : ℕ) : LineTests (power M k) (J ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact LineTests.of_equiv (ModSh.Equiv.refl X.𝒪.self)
  | succ k ih =>
    rw [pow_succ']
    exact hM.tensor ih

/-- Project only the differential factor; no functional on the kernel
needs to extend to its ambient Hodge piece. Then test the twisted section
of the kernel and multiply back the complementary line. -/
theorem DualTests.tensor_comparison (hK : DualTests K) (hM : LineTests M J)
    (v : H.toMod.Hom (K.tensor M)) {x : H.toMod η} (hx : v η x ≠ 0) :
    Approximable (J / H) := by
  obtain ⟨L,hL,f,hf⟩ := hM.project (K := K) hx
  let u : H.toMod.Hom (K.twist L) := (projectRight K f).comp v
  have hn : ModSh.lineCoeff u η ≠ 0 := by
    intro hz
    apply hf
    change u η x = 0
    rw [← ModSh.lineCoeff_apply,hz,smul_zero]
  have hr : K.TwRegOn (H⁻¹ * L) Set.univ (ModSh.lineCoeff (M := K.twist L) u) :=
    fun _ hy => ModSh.twist_twist_regAt.mp (ModSh.twRegOn_lineCoeff (M := K.twist L) u hy)
  have ha : Approximable (L / H) := by
    rw [div_eq_mul_inv,mul_comm]
    exact hK.approx_of_section hr hn
  simpa only [div_mul_div_cancel] using approx_mul hL ha

/-- Dual generation or line separation after the inverse determinant twist
is sufficient for the projection step. No regularity of a quotient is assumed. -/
theorem LineTests.of_lineSeparated (h : LineSeparated (M.twist J⁻¹)) : LineTests M J := by
  suffices LineTests ((M.twist J⁻¹).twist J) J by
    simpa only [ModSh.twist_twist,mul_inv_cancel,ModSh.twist_one] using this
  intro v hv
  obtain ⟨L,hL,f,hf⟩ := h v hv
  refine ⟨J * L,?_,f.twist J,hf⟩
  rwa [div_mul_eq_div_div,div_self',one_div]

/-- In relative dimension one no additional positivity of the cotangent
sheaf is needed: a one-form is its own top wedge. -/
theorem LineTests.log_curve {π : X ⟶ Sp ℂ} {D : Set X} (hd : SNCN π D 1) :
    LineTests (logCotangent π D) (logCanonical π D) := by
  obtain ⟨e⟩ := LineBundle.isomorphic_iff_equiv.mp hd.logCanonical_iso.symm
  exact .of_equiv (((logCotangent π D).exteriorOne.symm.trans hd.logCot.detEquiv).trans e)

/-- The exponent is the last nonzero iterate itself. In particular the
line comparison is produced, not a hypothesis about the weight of a
joint contraction. Vector bundles are required for the Hodge pieces,
not for the outgoing kernels. -/
theorem Chain.comparison [Nontrivial X] (π : X ⟶ Sp ℂ) [IsProper π]
    (C : Chain M E) (i : H.toMod.Hom E) (hi : i ≠ 0)
    (hpieces : ∀ j ≤ C.p₀, (C.piece j).VB) (hM : M.VB) (hH : Big H)
    (hweak : ∀ j ≤ C.p₀, DualTests (C.θ j).ker.mod) (hproj : LineTests M J) :
    ∃ k, 0 < k ∧ k ≤ C.p₀ ∧ C.κ i k ≠ 0 ∧ (∀ j, k < j → C.κ i j = 0) ∧
      Approximable (J ^ k / H) := by
  obtain ⟨k,hk,hle,hn,hmax,v,_,hv⟩ := C.positive_factor π i hi (hpieces 0 (Nat.zero_le _))
    hM hH (hweak 0 (Nat.zero_le _))
  obtain ⟨x,hx⟩ := generic_ne (C.κ i k) ((hpieces k hle).tensor (power_vb hM k)) hn
  have hx' : v η x ≠ 0 := by
    intro hz
    apply hx
    rw [← hv,ModSh.Hom.comp_stalk,LinearMap.comp_apply,hz,map_zero]
  exact ⟨k,hk,hle,hn,hmax,(hweak k hle).tensor_comparison (hproj.powers k) v hx'⟩

/-- In `Grading` every arrow already supplies the bundle on its source.
Only the final target needs an extra bundle hypothesis. -/
theorem grading_piece_vb (C : Grading M E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB) :
    ∀ j ≤ (Chain.ofGrading C).p₀, ((Chain.ofGrading C).piece j).VB := by
  induction C with
  | last a =>
    intro j hj
    cases j with
    | zero => exact a.hE.vb
    | succ j =>
      change j + 1 ≤ 0 + 1 at hj
      have : j = 0 := by omega
      subst j
      exact hb
  | cons a t ih =>
    intro j hj
    cases j with
    | zero => exact a.hE.vb
    | succ j => exact ih hb j (Nat.le_of_succ_le_succ hj)

/-! ## Testing a single terminal tensor at a fixed slope -/

/-- Only one nonvanishing evaluation is needed. The degree is twice the
power of the *given* big line; the test is not required to be symmetric. -/
def DiagonalAt (H : X.Line) (v : K η) : Prop :=
  ∃ b : ℕ, 0 < b ∧ ∃ φ : ModSh.Multi (fun _ : Fin (2*b) => K) (H^b).toMod,
    φ η (fun _ => v) ≠ 0

theorem DualTests.diagonalAt (h : DualTests K) (hH : Big H) (v : K η) (hv : v ≠ 0) :
    DiagonalAt H v := h v hv H hH 2 (by decide)

/-- Evaluating at a twisted section produces a section of `(L²/H)^b`.
The remaining big factor is H, not an assumed positivity of L. -/
theorem DiagonalAt.big_of_section {w : K.Raw} (h : DiagonalAt H (w η))
    (hH : Big H) (hw : K.TwRegOn (H⁻¹ * L) Set.univ w) : Big L := by
  obtain ⟨b,hb,φ,hφ⟩ := h
  have he : Eff ((H * (L / H) ^ 2) ^ b) := by
    rw [mul_pow, ← pow_mul, mul_comm, div_eq_mul_inv, mul_comm L]
    exact eff_iff_atGen.mpr ⟨_,reg_diagonal φ hw,hφ⟩
  have ht := hH.mul_qEff (show QEff (H * (L / H) ^ 2) from ⟨b,hb,he⟩)
  rw [← mul_assoc, ← sq, ← mul_pow, mul_div_cancel] at ht
  exact ht.of_pow (by decide : 0 < 2)

/-- A test on a *particular* sheaf map. The cotangent factor need not be
separated by a family of lines. No division of a tensor into pure factors. -/
def TerminalTest (J : X.Line) (u : H.toMod.Hom (K.tensor M)) : Prop :=
  ∃ L : X.Line, Approximable (J / L) ∧ ∃ f : M.Hom L.toMod,
    DiagonalAt (K := K) H (ModSh.lineCoeff ((projectRight K f).comp u) η)

theorem TerminalTest.big (hH : Big H) {u : H.toMod.Hom (K.tensor M)}
    (h : TerminalTest J u) : Big J := by
  obtain ⟨L,hL,f,hf⟩ := h
  let w : H.toMod.Hom (K.twist L) := (projectRight K f).comp u
  have hr : K.TwRegOn (H⁻¹ * L) Set.univ (ModSh.lineCoeff (M := K.twist L) w) :=
    fun _ hy => ModSh.twist_twist_regAt.mp (ModSh.twRegOn_lineCoeff (M := K.twist L) w hy)
  have hb := hL.big_mul_pow (hf.big_of_section hH hr) 1
  rwa [pow_one, mul_div_cancel] at hb

/-- A nonzero map into an outgoing kernel tensored with a bundle is
nonzero generically, although the outgoing kernel may not be a bundle. -/
theorem generic_kernel_tensor {P : ModSh.{0,0,0} X.𝒪} (θ : E.Hom F)
    (hE : E.VB) (hM : M.VB) (u : P.Hom (θ.ker.mod.tensor M)) (hu : u ≠ 0) :
    ∃ x : P η, u η x ≠ 0 := by
  let j := θ.ker.subtype.tensor (.id M)
  have hn : j.comp u ≠ 0 := by
    intro hz
    apply hu
    apply ModSh.Hom.ext
    funext x
    apply LinearMap.ext
    intro v
    apply kerTensor_inj θ hM x
    rw [ModSh.Hom.zero_stalk, LinearMap.zero_apply, map_zero]
    exact congrArg (fun g => g.stalk x v) hz
  obtain ⟨x,hx⟩ := generic_ne (j.comp u) (hE.tensor hM) hn
  refine ⟨x,fun hz => hx ?_⟩
  rw [ModSh.Hom.comp_stalk,LinearMap.comp_apply,hz,map_zero]

/-- Standard separation hypotheses imply the single test; for the kernel
only this slope and this line are used, not all big perturbations. -/
theorem LineTests.terminalTest (hM : LineTests M J)
    (u : H.toMod.Hom (K.tensor M)) {x : H.toMod η} (hx : u η x ≠ 0)
    (hK : ∀ v : K η, v ≠ 0 → DiagonalAt H v) : TerminalTest J u := by
  obtain ⟨L,hL,f,hf⟩ := hM.project (K := K) hx
  refine ⟨L,hL,f,hK _ ?_⟩
  intro hz
  apply hf
  change ((projectRight K f).comp u) η x = 0
  rw [← ModSh.lineCoeff_apply,hz,smul_zero]

#print axioms DualTests.diagonalAt
#print axioms DiagonalAt.big_of_section
#print axioms TerminalTest.big
#print axioms generic_kernel_tensor
#print axioms LineTests.terminalTest

#print axioms dualTests_of_generic_powers
#print axioms dualTests_of_lineSeparated
#print axioms DualTests.approx_of_section
#print axioms Chain.positive_factor
#print axioms LineTests.powers
#print axioms LineTests.of_lineSeparated
#print axioms LineTests.log_curve
#print axioms DualTests.tensor_comparison
#print axioms Chain.comparison
end Positive.Active.Deng

open Set Filter Topology CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction
open Deng Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

/-- On the actual twisted sheet the source is the pullback in (6.6).
Its bigness follows from the zeroth twist. All tests refer to this one
model; no `Comparison`, big log-canonical line or chosen order is assumed. -/
theorem Twisted.deep_of_grading (T : r.Twisted W D l) [Nontrivial T.B.Z.X]
    {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent (T.B.μ.hom ≫ W.T.π) T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
    (hweak : ∀ j ≤ (Chain.ofGrading C).p₀, DualTests ((Chain.ofGrading C).θ j).ker.mod)
    (hproj : LineTests (logCotangent (T.B.μ.hom ≫ W.T.π) T.B.boundary.divisor)
      (logCanonical (T.B.μ.hom ≫ W.T.π) T.B.boundary.divisor)) : F.DeepComparison := by
  have := T.B.proj
  have : IsProper T.B.Z.π := IsProjective.isProper T.B.Z.π
  have hH : Big (T.B.μ.hom.lineMap D) := by
    simpa only [SheetModel.twist,pow_zero,div_one] using T.big 0 (Nat.zero_le _)
  have hd := Higgs.sncn_of_dim T.B.boundary.crossings
  obtain ⟨k,hk,hle,_,_,hc⟩ := (Chain.ofGrading C).comparison T.B.Z.π i hi
    (grading_piece_vb C hb) hd.logCot.vb hH hweak hproj
  exact ⟨r,W,D,l,T,k,hk,hle.trans (hlen.trans (Nat.le_succ l)),hc⟩

#print axioms Twisted.deep_of_grading
end Positive.Active.SelectedFrame.Restriction
end
