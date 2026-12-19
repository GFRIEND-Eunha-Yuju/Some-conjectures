import HiggsFibre

/-! # From period charts to sections on projective models of a fibre

The local comparison uses the point of the chosen model above the quotient.
The contraction may be restricted to a bundle mapping into its source.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Vojta.Geometry.Numerical
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter
namespace Higgs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n : ℕ}

variable {Z : Scheme.{0}} {N E : ModSh.{0,0,0} Z.𝒪} {ω : E.Hom N}

/-- First-order form of `[A,P]=A` on each filtration step. The original
flag graph gives the class of the derivative of *any* degree lift. -/
theorem DegreeLift.graph_mod {F : Cn n → Flag M} {z : Cn n} {T : Cn n → V →L[ℂ] V}
    (hT : DegreeLift F z T) (h : Horizontal (fun y => (F y).fil) z)
    (u : Cn n) (p : ℤ) (v : V) (hv : v ∈ (F z).fil p) :
    fderiv ℂ T z u v - fderiv ℂ (fun y => (F z).graph (F y) p) z u v ∈ (F z).fil p := by
  obtain ⟨s,hs,hsz,hsd⟩ := h.lift p v hv
  let t := fun y => T y (s y) - (p : ℂ) • s y
  have ht : IsSection (fun y => (F y).fil) z p t := by
    have ht' : AnalyticAt ℂ (fun y => T y (s y)) z :=
      ((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp (hT.hol.prod hs.hol)
    refine ⟨ht'.sub (analyticAt_const.smul hs.hol), ?_⟩
    filter_upwards [hs.mem,hT.preserves] with y hy hp
    exact sub_mem (hp p _ hy) (Submodule.smul_mem _ _ hy)
  have htz : t z ∈ (F z).fil (p+1) := by
    dsimp only [t]; rw [hT.value,hsz]
    exact degree_mod_next _ _ _ hv
  obtain ⟨r,hr,he,hrd⟩ := h.lift _ _ htz
  have hr' : IsSection (fun y => (F y).fil) z p r :=
    ⟨hr.hol,hr.mem.mono fun y hy => (F y).pos.anti (by omega) hy⟩
  have hu : fderiv ℂ r z u ∈ (F z).fil p := by simpa using hrd u
  have hdt := h.fderiv_graph_of_section (F z).mem_hood ht u (t z) rfl
  rw [h.fderiv_graph_of_section (F z).mem_hood hr' u _ (by rw [he]),
    Flag.graph_eq (F z).mem_hood hu, sub_self, eq_comm, sub_eq_zero] at hdt
  have hm : fderiv ℂ t z u ∈ (F z).fil p := hdt.symm ▸ (F z).graph_mem _ _ _
  have ha := degree_mod_next (F z) (p-1) _ (hsd u)
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one, sub_smul, one_smul] at ha
  have de := ((hT.hol.differentiableAt.hasFDerivAt.clm_apply hs.hol.differentiableAt.hasFDerivAt).sub
    (hs.hol.differentiableAt.hasFDerivAt.const_smul (p : ℂ))).fderiv
  change fderiv ℂ ((fun y => T y (s y)) - (p : ℂ) • s) z u ∈ (F z).fil p at hm
  rw [de] at hm
  change T z (fderiv ℂ s z u) + fderiv ℂ T z u (s z) - (p : ℂ) • (fderiv ℂ s z u) ∈ (F z).fil p at hm
  rw [hT.value,hsz] at hm
  rw [h.fderiv_graph_of_section (F z).mem_hood hs u v (by rw [hsz])]
  have hx := add_mem (sub_mem hm ha) ((F z).graph_mem (F z) p (fderiv ℂ s z u))
  convert hx using 1
  abel

/-- Compare coefficients directly with the original flag graph. -/
def GraphFormula (F : Cn n → Flag M) (z : Cn n) (x : Z.pt ℂ) (ω : E.Hom N)
    (b : Basis (Fin n) (Z.Os x.support) (N x.support)) {k : ℕ}
    (a : Fin k → E x.support) (R : Fin k → V →ₗ[ℂ] V) : Prop :=
  ∀ (j : Fin n) (p : ℤ) (v : V), v ∈ (F z).fil p →
    fderiv ℂ (fun y => (F z).graph (F y) p) z (Pi.basisFun ℂ (Fin n) j) v -
      ∑ i, x.evalOs (b.repr (ω x.support (a i)) j) • R i v ∈ (F z).fil p

theorem GraphFormula.degreeFormula {F : Cn n → Flag M} {z : Cn n} {x : Z.pt ℂ}
    {b : Basis (Fin n) (Z.Os x.support) (N x.support)} {k : ℕ} {a : Fin k → E x.support}
    {R : Fin k → V →ₗ[ℂ] V} {T : Cn n → V →L[ℂ] V} (hf : GraphFormula F z x ω b a R)
    (h : Horizontal (fun y => (F y).fil) z) (ht : DegreeLift F z T) :
    DegreeFormula F z x ω b a R T := by
  intro j p v hv
  simpa only [sub_add_sub_cancel] using
    add_mem (ht.graph_mod h (Pi.basisFun ℂ (Fin n) j) p v hv) (hf j p v hv)

/-- On an open chart choose a fixed family of local algebraic sections and a
cotangent frame. The relation `liesOver` specifies the allowed lifts of each
chart point to the projective model. Only the degree column is compared. -/
def ChartComparison {X : Type} [TopologicalSpace X] [Plots X] (A : Set X) (q : X → Flag M)
    (n : ℕ) (ω : E.Hom N) (liesOver : X → Z.pt ℂ → Prop) : Prop :=
  ∃ (c : Analytic.Chart X (Cn n)) (U : Set (Cn n)), IsOpen U ∧ U.Nonempty ∧
    U ⊆ c.target ∩ c.symm ⁻¹' A ∧
    ∃ (m : Fin n → ∀ y : Z, N y) (k : ℕ) (a : Fin k → ∀ y : Z, E y),
      ∀ z ∈ U, ∃ (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support))
        (R : Fin k → V →ₗ[ℂ] V), liesOver (c.symm z) x ∧
        (∀ j, N.RegAt x.support (m j) ∧ b j = m j x.support) ∧
        (∀ i, E.RegAt x.support (a i)) ∧
        GraphFormula (q ∘ c.symm) z x ω b (fun i => a i x.support) R

variable {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}
  {liesOver : X → Z.pt ℂ → Prop}

theorem ChartComparison.stalk (hf : ChartComparison A q n ω liesOver) (hh : ChartHorizontal A q)
    (hi : ChartImmersion A q) :
    ∃ (x : Z.pt ℂ) (r : X), r ∈ A ∧ liesOver r x ∧ Function.Surjective (ω x.support) := by
  obtain ⟨c,U,ho,⟨y,hy⟩,hu,m,k,a,hm⟩ := hf
  obtain ⟨z,hz,hc,hi'⟩ := mem_closure_iff.mp ((hi c).2 (hu hy)) U ho hy
  obtain ⟨x,b,R,hx,_,_,hR⟩ := hm z hz
  have hF : Horizontal (fun y => ((q ∘ c.symm) y).fil) z := hh c z hc.1 hc.2
  obtain ⟨T,hT,_⟩ := exists_degreeLift hF (ho.mem_nhds hz)
  exact ⟨x,c.symm z,hc.2,hx,(hR.degreeFormula hF hT).surjective hT hF hi'⟩

/-- Forget the extra conditions on the chart to apply the generic isomorphism
criterion. This records injectivity of the map into the original source. -/
theorem ChartComparison.injective [IsIntegral Z] {W : ModSh.{0,0,0} Z.𝒪}
    {ψ : W.Hom N} {φ : E.Hom W} (hf : ChartComparison A q n (ψ.comp φ) liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (he : E.VBOfRank n)
    (hn : N.VBOfRank n) : Function.Injective (φ (genericPoint Z)) := by
  have h : ChartFormula A q n (ψ.comp φ) := by
    obtain ⟨c,U,ho,hu,hs,_,k,a,hd⟩ := hf
    refine ⟨c,U,ho,hu,hs,fun z hz => ?_⟩
    obtain ⟨x,b,R,_,_,_,hR⟩ := hd z hz
    have hF : Horizontal (fun y => ((q ∘ c.symm) y).fil) z := hh c z (hs hz).1 (hs hz).2
    exact ⟨x,b,k,fun i => a i x.support,R,fun _ ht _ => hR.degreeFormula hF ht⟩
  intro t t' ht
  exact (h.bijective hh hi he hn).1 (congrArg (ψ (genericPoint Z)) ht)

section Growth
variable {π : Z ⟶ Sp ℂ} {W K : Z.Line} {l : ℕ}

/-- One hyperplane comparison. Both degrees may depend on the model. -/
def CutSample (π : Z ⟶ Sp ℂ) (W K : Z.Line) (l : ℕ) : Prop :=
  ∃ (T : Scheme.{0}) (j : T ⟶ Z) (_ : IsClosedImmersion j) (s : Z.Raw), Cut j K s ∧
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ l * b ∧
      (b : ℤ) * hd (j ≫ π) (j.lineMap (W ^ a)) < hd π (W ^ a)

/-- A single sufficiently high sample allows equality in the ratio test.
Adding just one to the exponent absorbs the rounding loss. -/
theorem CutSample.of_ratio {T : Scheme.{0}} {j : T ⟶ Z} [IsClosedImmersion j]
    {s : Z.Raw} (hc : Cut j K s) (hl : 0 < l) {a : ℕ} (ha : (l+l+1)*l ≤ a)
    (hp : 0 < hd π (W ^ a))
    (hr : (a : ℤ) * hd (j ≫ π) (j.lineMap (W ^ a)) ≤ (l : ℤ) * hd π (W ^ a)) :
    CutSample π W K (l+1) := by
  have hq := (Nat.le_div_iff_mul_le hl).mpr ha
  let b := a / l - 1
  have hqb : a / l = b + 1 := by dsimp [b]; omega
  have h₁ := Nat.div_mul_le_self a l
  have h₂ := Nat.mod_add_div a l
  have h₃ := Nat.mod_lt a hl
  rw [hqb, Nat.add_mul, one_mul, Nat.mul_comm b] at h₁
  rw [hqb, Nat.mul_add, mul_one] at h₂
  have hba : l * b < a := by omega
  refine ⟨T,j,inferInstance,s,hc,a,b,by omega,by omega,?_,?_⟩
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · have hba' : (l : ℤ) * b < a := by exact_mod_cast hba
    apply lt_of_mul_lt_mul_left _ (Int.natCast_nonneg l)
    rw [← mul_assoc]
    have hz := hd_nonneg (j ≫ π) (j.lineMap (W ^ a))
    rcases hz.eq_or_lt with he | hpos
    · rw [← he, mul_zero]
      exact mul_pos (by exact_mod_cast hl) hp
    · exact (mul_lt_mul_of_pos_right hba' hpos).trans_le hr

theorem SliceGrowth.sample (hl : 0 < l) (hg : SliceGrowth π W K l) : CutSample π W K (l+1) := by
  obtain ⟨T,j,hj,s,hc,hg⟩ := hg
  obtain ⟨a,ha,hp,hr⟩ := hg ((l+l+1)*l)
  exact CutSample.of_ratio hc hl ha hp hr

variable [IsIntegral Z]

/-- A nonzero evaluation at any stalk suffices, even for a singular
kernel. Extend the inputs separately and use regularity of the value. -/
theorem KernelForm.generic_of_stalk {r d : ℕ} (φ : KernelForm E r d W) {x : Z}
    (hx : φ x ≠ 0) : φ (genericPoint Z) ≠ 0 := by
  intro he
  apply hx
  apply MultilinearMap.ext
  intro v
  choose a ha ea using fun i => (E.exterior r).exists_regAt (v i)
  have hr := LineBundle.toMod_regAt.mp (φ.regAt (v := a) ha)
  have hg := DFunLike.congr_fun he (fun i => a i (genericPoint Z))
  rw [← funext ea]
  exact hr.eq_apply (W.reg_zero x) hg

/-- A single cut controls the normalized numerical weight. -/
theorem CutSample.approximable [IsProjective π] (hg : CutSample π W K l)
    (hk : Big K) (hgg : K.GloballyGenerated) : Approximable (W ^ l / K) := by
  obtain ⟨T,j,hj,s,hc,a,b,ha,hb,hab,hg⟩ := hg
  have ht := hd_loss π hc hgg (W ^ a) b
  have he : Eff (W ^ a / K ^ b) := (eff_iff_hd π).mpr (by omega)
  exact (approximable_of_qEff he.qEff).clear_slope (approximable_of_qEff hk.qEff) ha hb hab

/-- One cut of the net weight already gives the joint estimate, with
no sign assumption on the line receiving the kernel form. -/
theorem Balance.of_net_sample [IsProjective π] {B : Z.Line}
    (hk : Big K) (hgg : K.GloballyGenerated) (hg : CutSample π (W / B) K l) :
    Balance W B K l := by
  intro F hF hf
  have h := approx_nonneg π hf hk (hg.approximable hk hgg)
  rw [numClass_div π, numClass_pow π, numClass_div π, map_sub, map_nsmul,
    nsmul_eq_mul, map_sub, hF] at h
  exact sub_nonneg.mp h

/-- Quantified positive kernel cost. At exponent `l+1`, degree `d` can
absorb a twist of `b` copies of the base line if `l*(l+1)*b ≤ d`. -/
theorem Balance.of_cost (π : Z ⟶ Sp ℂ) [IsProjective π] {B : Z.Line} {d b : ℕ}
    (hk : Big K) (hl : 0 < l) (hw : Approximable (W ^ l / K))
    (ht : Approximable (K ^ b / B)) (hc : l * (l+1) * b ≤ d) :
    Balance (W ^ d) B (K ^ d) (l+1) := by
  intro F hF hf
  have hw' := approx_nonneg π hf hk hw
  have ht' := approx_nonneg π hf hk ht
  have hk' := approx_nonneg π hf hk (approximable_of_qEff hk.qEff)
  rw [numClass_div π, numClass_pow π, map_sub, map_nsmul, nsmul_eq_mul] at hw' ht'
  rw [numClass_pow π, map_nsmul, nsmul_eq_mul] at hF ⊢
  rw [← hF, Nat.cast_add, Nat.cast_one]
  have h₁ := mul_nonneg (show 0 ≤ ((l : ℝ)+1)*d by positivity) hw'
  have h₂ := mul_nonneg (show 0 ≤ (l : ℝ)*(l+1) by positivity) ht'
  have h₃ := mul_nonneg (sub_nonneg.mpr (show (l : ℝ)*(l+1)*b ≤ d by exact_mod_cast hc)) hk'
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < l by exact_mod_cast hl)
  linarith only [h₁,h₂,h₃]

/-- The original slice-growth input plus one positive-cost kernel twist
implies the full-string numerical test. No extra row maps are needed. -/
theorem Balance.of_slice_cost [IsProjective π] [CompactSpace Z] [QuasiSeparatedSpace Z]
    {C : Grading N E} {B : Z.Line} {d b : ℕ} (hk : Big K) (hgg : K.GloballyGenerated)
    (hl : 0 < l) (hg : SliceGrowth π C.weight K l) (ht : Approximable (K ^ b / B))
    (hc : l * (l+1) * b ≤ d) : Balance (C.weight ^ d) B (K ^ d) (l+1) := by
  have hs : C.TwistedSections K l := .of_slice_growth hl hgg hg
  exact Balance.of_cost π hk hl (hs.weight hk) ht hc

theorem scalarArrow_det (ω : E.Hom N) (he : E.VBOfRank n) :
    (Grading.last (scalarArrow ω he)).source.detLine.Isomorphic E.detLine := by
  have h1 : (1 : Z.Line).toMod.VBOfRank 1 := (scalarArrow ω he).hG
  have e : Z.𝒪.self.detLine.Isomorphic 1 :=
    LineBundle.isomorphic_iff_equiv.mpr ⟨h1.detEquiv.symm.trans (1 : Z.Line).toMod.exteriorOne⟩
  refine (Grading.last (scalarArrow ω he)).detLine.trans ?_
  change (Z.𝒪.self.detLine ^ n * E.detLine ^ (1 : ℕ)).Isomorphic E.detLine
  simpa only [one_pow, pow_one, one_mul] using
    ((e.pow n).mul (LineBundle.Isomorphic.refl E.detLine))

/-- Twisted determinant sections from an untwisted sample on a line
isomorphic to the source determinant. -/
theorem Grading.TwistedSections.of_sample [IsProjective π] {C : Grading N E}
    (e : C.source.detLine.Isomorphic W) (hk : K.GloballyGenerated)
    (hg : CutSample π W K l) : C.TwistedSections K l := by
  obtain ⟨T,j,hj,s,hc,a,b,ha,hb,hab,hg⟩ := hg
  have ht := hd_loss π hc hk (W ^ a) b
  have he : Eff (W ^ a / K ^ b) := (eff_iff_hd π).mpr (by omega)
  apply Grading.TwistedSections.of_qEff _ ha hb hab
  rw [div_eq_mul_inv] at he ⊢
  exact (((e.pow a).mul (.refl _)).eff_iff.mpr he).qEff

/-- For a string of any length the pointwise period comparison fixes the
exterior degree of the kernel. A single nonzero regular form of arbitrary
power then gives the effective residual divisor, even for singular kernels. -/
theorem ChartComparison.residual (π : Z ⟶ Sp ℂ) [Smooth π]
    {C : Grading N E} (hf : ChartComparison A q n C.contraction liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (hn : N.VBOfRank n)
    {d : ℕ} {B : Z.Line} (φ : KernelForm C.contraction.ker.mod (C.rank-n) d B)
    (hp : φ (genericPoint Z) ≠ 0) : Eff (B * (N.detLine ^ d / C.weight ^ d)) := by
  obtain ⟨x,_,_,_,hx⟩ := hf.stalk hh hi
  have hs := C.surjective (C.separates_of_stalk hn hx)
  have hu : C.source.VBOfRank (C.rank-n+n) := by
    let : Field (Z.𝒪 (genericPoint Z)) := inferInstanceAs (Field Z.Fn)
    let := (C.vb.vb (genericPoint Z)).finite
    have hle : n ≤ C.rank := by
      rw [← hn.finrank (genericPoint Z), ← C.vb.finrank (genericPoint Z)]
      exact LinearMap.finrank_le_finrank_of_surjective hs
    rw [Nat.sub_add_cancel hle]
    exact C.vb
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have he := eff_det_of_kernel (normal_of_smooth π) C.contraction hu hn hs φ hp
  rw [div_pow, div_eq_mul_inv] at he
  rw [div_eq_mul_inv]
  exact ((LineBundle.Isomorphic.refl B).mul ((LineBundle.Isomorphic.refl _).mul
    (C.detLine.pow d).inv)).eff_iff.mp he

/-- Amortize the cost of the kernel against the full Hodge weight. The
power `d` used to test the kernel disappears from the comparison exponent. -/
theorem ChartComparison.big_of_balance (π : Z ⟶ Sp ℂ) [IsProjective π] [Smooth π]
    {C : Grading N E} (hf : ChartComparison A q n C.contraction liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (hn : N.VBOfRank n)
    {d : ℕ} {B : Z.Line} (hd : 0 < d) (φ : KernelForm C.contraction.ker.mod (C.rank-n) d B)
    (hp : φ (genericPoint Z) ≠ 0) (hk : Big K)
    (hb : Balance (C.weight ^ d) B (K ^ d) l) :
    Big ((N.detLine ^ (l+1) / K) ^ d) := by
  have he := hf.residual π hh hi hn φ hp
  rw [div_pow, pow_right_comm]
  exact hb.big_of_residual π (hk.pow hd) he

/-- A single twist by the base comparison line. Only the integer slope of
this twist needs to be checked. The two possible inputs are one sample
or the ordinary asymptotic slice comparison of `ModelHiggs`. -/
theorem Balance.of_base_twist [IsProjective π] [CompactSpace Z] [QuasiSeparatedSpace Z]
    {C : Grading N E} {d b : ℕ} (hk : Big K) (hgg : K.GloballyGenerated)
    (hl : 0 < l) (hg : CutSample π C.weight K l ∨ SliceGrowth π C.weight K l)
    (hc : l * (l+1) * b ≤ d) : Balance (C.weight ^ d) (K ^ b) (K ^ d) (l+1) := by
  have ht : Approximable (K ^ b / K ^ b) := by
    rw [div_eq_mul_inv, mul_inv_cancel]
    exact approximable_of_qEff qEff_one
  rcases hg with hs | hs
  · exact Balance.of_cost π hk hl (hs.approximable hk hgg) ht hc
  · exact Balance.of_slice_cost (C := C) hk hgg hl hs ht hc

/-- The logarithmic determinant estimate requires only one kernel test
at the chosen polarization. Both powers in that test may vary by model. -/
theorem ChartComparison.big_of_slice_form [IsProjective π] [Smooth π]
    [CompactSpace Z] [QuasiSeparatedSpace Z] {C : Grading N E}
    (hf : ChartComparison A q n C.contraction liesOver) (hh : ChartHorizontal A q)
    (hi : ChartImmersion A q) (hn : N.VBOfRank n) (hk : Big K) (hgg : K.GloballyGenerated)
    (hl : 0 < l) (hg : CutSample π C.weight K l ∨ SliceGrowth π C.weight K l)
    {d b : ℕ} (hd : 0 < d) (hc : l * (l+1) * b ≤ d)
    (φ : KernelForm C.contraction.ker.mod (C.rank-n) d (K ^ b))
    (hp : φ (genericPoint Z) ≠ 0) : Big ((N.detLine ^ (l+2) / K) ^ d) := by
  exact hf.big_of_balance π hh hi hn hd φ hp hk
    (Balance.of_base_twist (C := C) hk hgg hl hg hc)

/-- A comparison on the pulled-back bundle suffices even if its map to
the original contraction source loses rank. The kernel belongs to the
composite, so an injectivity hypothesis on the bundle map is unnecessary. -/
theorem ChartComparison.pulled_form (π : Z ⟶ Sp ℂ) [Smooth π]
    {Y : Scheme.{0}} [IsIntegral Y] {U : ModSh.{0,0,0} Y.𝒪} (μ : Z ⟶ Y)
    {ω : (μ.map𝒪.pullMod U).Hom N} (hf : ChartComparison A q n ω liesOver)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q) (hn : N.VBOfRank n)
    {r d b : ℕ} (hu : U.VBOfRank r) (hb : b ≤ d)
    (φ : KernelForm ω.ker.mod (r-n) d ((μ.lineMap U.detLine) ^ b))
    (hp : φ (genericPoint Z) ≠ 0) : Eff (N.detLine ^ d / μ.lineMap U.detLine ^ (d-b)) := by
  obtain ⟨x,_,_,_,hx⟩ := hf.stalk hh hi
  let C := Grading.last (scalarArrow ω (hu.pull μ))
  have hs : Function.Surjective (C.contraction x.support) := by
    intro m
    obtain ⟨v,rfl⟩ := hx m
    exact ⟨_,scalarArrow_contract ω (hu.pull μ) _ v⟩
  have hg := C.surjective (C.separates_of_stalk hn hs)
  have hω : Function.Surjective (ω (genericPoint Z)) := by
    intro m
    obtain ⟨w,rfl⟩ := hg m
    obtain ⟨v,rfl⟩ := ((μ.map𝒪.pullMod U).tensorLid.symm (genericPoint Z)).surjective w
    exact ⟨v,(scalarArrow_contract ω (hu.pull μ) _ v).symm⟩
  have hr : n ≤ r := by
    let : Field (Z.𝒪 (genericPoint Z)) := inferInstanceAs (Field Z.Fn)
    let := ((hu.pull μ).vb (genericPoint Z)).finite
    rw [← hn.finrank (genericPoint Z), ← (hu.pull μ).finrank (genericPoint Z)]
    exact LinearMap.finrank_le_finrank_of_surjective hω
  have hu' : (μ.map𝒪.pullMod U).VBOfRank (r-n+n) := by
    rw [Nat.sub_add_cancel hr]
    exact hu.pull μ
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have he := eff_det_of_kernel (normal_of_smooth π) ω hu' hn hω φ hp
  let K := μ.lineMap U.detLine
  have he' : Eff (K ^ b * (N.detLine / K) ^ d) := by
    rw [div_eq_mul_inv] at he ⊢
    exact ((LineBundle.Isomorphic.refl _).mul
      (((LineBundle.Isomorphic.refl _).mul (hu.detLine_pull μ).inv).pow d)).eff_iff.mp he
  rw [div_pow, show K ^ d = K ^ b * K ^ (d-b) by rw [← pow_add, Nat.add_sub_of_le hb],
    div_mul_eq_div_div, ← mul_div_assoc, ← mul_div_assoc, mul_div_cancel_left] at he'
  exact he'

end Growth
end Higgs

section Models
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O : SchFT ℂ}
  {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
  {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
  {B : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {A : J.obj.ratPt → Set J.obj.ratPt} {q : J.obj.ratPt → J.obj.ratPt → Flag M}

/-- Selected columns of an arbitrary Higgs string on the model. The point
above the chart and the algebraic point have the same image in the base.
The bundle is chosen from a finite list on the compactification. -/
def PeriodColumns (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) (A : J.obj.ratPt → Set J.obj.ratPt)
    (q : J.obj.ratPt → J.obj.ratPt → Flag M) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
  ∃ (F : Type) (_ : Finite F) (U : F → ModSh.{0,0,0} Y.X.𝒪),
    Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
      ∃ (i : F) (t : J.obj.ratPt) (W : ModSh.{0,0,0} Z.X.𝒪)
        (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) W)
        (φ : (μ.hom.map𝒪.pullMod (U i)).Hom C.source),
        Big (U i).detLine ∧ (U i).VBOfRank (dim Y.X) ∧
        Higgs.ChartComparison (A t) (q t) (dim Y.X) (C.contraction.comp φ)
          (fun r x => ∃ (s : X) (y : Z.ratPt), B.obj s = r ∧ y.val = x ∧ μ.pt y = j.pt (B.base s))

/-- The scalar contraction grading on the selected columns supplies all the
rank, kernel, section and point conditions of the original interface. -/
theorem RankSections.of_period_columns (hh : ∀ i, ChartHorizontal (A i) (q i))
    (hi : ∀ i, ChartImmersion (A i) (q i)) (data : PeriodColumns B hf h A q) :
    RankSections B hf h := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨F,hF,U,d⟩ := data Y j hd ι I hs he
  refine ⟨F,hF,fun i => (U i).detLine,fun _ _ => 1,dim Y.X + 1,?_⟩
  intro A' hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,t,W,C,φ,hbig,hu,hform⟩ := d A' ρ Z w μ hr hc pb hdim P
  let E' := μ.hom.map𝒪.pullMod (U i)
  let ω := C.contraction.comp φ
  let D := Higgs.Grading.last (Higgs.scalarArrow ω (hu.pull μ.hom))
  have heq : D.rank = dim Y.X := Nat.one_mul _
  obtain ⟨x,_,_,_,hx⟩ := hform.stalk (hh t) (hi t)
  have hs' : Function.Surjective (D.contraction x.support) := by
    intro m
    obtain ⟨v,rfl⟩ := hx m
    exact ⟨_,Higgs.scalarArrow_contract ω (hu.pull μ.hom) _ v⟩
  refine ⟨i,E',D,hbig,trivial,le_rfl,?_,⟨x,D.detects_of_stalk x hs'⟩, Or.inr (Or.inl heq.le)⟩
  exact D.sections_of_pullback μ.hom (heq.symm ▸ hu) E'.tensorLid.symm.toHom
    (x := x.support) (E'.tensorLid.symm x.support).injective

/-- On each model we may select any bundle of at most the dimension of
its base, and map it into the source of the full Higgs string. Only one
untwisted count on this bundle's determinant is required. -/
def PeriodGrowth (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) (A : J.obj.ratPt → Set J.obj.ratPt)
    (q : J.obj.ratPt → J.obj.ratPt → Flag M) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
  ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (c : F → ℕ),
    Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
      ∃ (i : F) (t : J.obj.ratPt) (U W : ModSh.{0,0,0} Z.X.𝒪)
        (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) W)
        (φ : U.Hom C.source) (r : ℕ), U.VBOfRank r ∧ r ≤ dim Y.X ∧
        Big (K i) ∧ (K i).GloballyGenerated ∧
        Higgs.CutSample Z.π U.detLine (μ.hom.lineMap (K i)) (c i) ∧
        Higgs.ChartComparison (A t) (q t) (dim Y.X) (C.contraction.comp φ)
          (fun r x => ∃ (s : X) (y : Z.ratPt), B.obj s = r ∧ y.val = x ∧ μ.pt y = j.pt (B.base s))

/-- Pass directly from a period comparison and a cutting estimate to
`RankSections`. The original Higgs string may have arbitrarily large rank. -/
theorem RankSections.of_period_growth (hh : ∀ i, ChartHorizontal (A i) (q i))
    (hi : ∀ i, ChartImmersion (A i) (q i)) (data : PeriodGrowth B hf h A q) :
    RankSections B hf h := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨F,hF,K,c,d⟩ := data Y j hd ι I hs he
  refine ⟨F,hF,K,fun i _ => c i,dim Y.X + 1,?_⟩
  intro A' hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,t,U,W,C,φ,r,hu,hle,hbig,hk,hg,hform⟩ := d A' ρ Z w μ hr hc pb hdim P
  let ω := C.contraction.comp φ
  let D := Higgs.Grading.last (Higgs.scalarArrow ω hu)
  have heq : D.rank = r := Nat.one_mul _
  obtain ⟨x,_,_,_,hx⟩ := hform.stalk (hh t) (hi t)
  have hs' : Function.Surjective (D.contraction x.support) := by
    intro m
    obtain ⟨v,rfl⟩ := hx m
    exact ⟨_,Higgs.scalarArrow_contract ω hu _ v⟩
  exact ⟨i,U,D,hbig,trivial,Nat.add_le_add_right hle 1,
    .of_sample (Higgs.scalarArrow_det ω hu) (hk.pull μ.hom) hg,
    ⟨x,D.detects_of_stalk x hs'⟩,Or.inr (Or.inl (heq.le.trans hle))⟩

/-- On each base compactification choose finitely many bundles with
period-separating determinant sections. The model data consist of a map
into the Higgs source, comparison on a chart and one form on the kernel
of the composite. The ranks of the two sources need not agree. -/
def PeriodExtensions (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) (A : J.obj.ratPt → Set J.obj.ratPt)
    (q : J.obj.ratPt → J.obj.ratPt → Flag M) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
  ∃ (F : Type) (_ : Finite F) (U : F → ModSh.{0,0,0} Y.X.𝒪) (c : F → ℕ),
    (∀ i, Nonempty (PeriodSections Y (U i).detLine)) ∧
    Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
      ∃ (i : F) (t : J.obj.ratPt) (W : ModSh.{0,0,0} Z.X.𝒪)
        (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) W)
        (ψ : (μ.hom.map𝒪.pullMod (U i)).Hom C.source) (r d b : ℕ)
        (φ : Higgs.KernelForm (C.contraction.comp ψ).ker.mod (r - dim Y.X) d
          (μ.hom.lineMap (U i).detLine ^ b)),
        (U i).VBOfRank r ∧ b < d ∧ d ≤ c i * (d-b) ∧ (∃ x : Z.X, φ x ≠ 0) ∧
        Higgs.ChartComparison (A t) (q t) (dim Y.X) (C.contraction.comp ψ)
          (fun r x => ∃ (s : X) (y : Z.ratPt), B.obj s = r ∧ y.val = x ∧ μ.pt y = j.pt (B.base s))

/-- The exact denominator `d-b` is retained. No estimates for the number
of sections on the covers or sign tests on the kernel are used. -/
theorem RankSections.of_period_extensions (hh : ∀ i, ChartHorizontal (A i) (q i))
    (hi : ∀ i, ChartImmersion (A i) (q i)) (data : PeriodExtensions B hf h A q) :
    RankSections B hf h := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨F,hF,U,c,sec,test⟩ := data Y j hd ι I hs he
  refine ⟨F,hF,fun i => (U i).detLine,fun i _ => c i,dim Y.X + 1,?_⟩
  intro A' hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,t,W,C,ψ,r,d,b,φ,hu,hb,hd',⟨y,hφ⟩,hform⟩ := test A' ρ Z w μ hr hc pb hdim P
  have hn := (Higgs.sncn_of_dim P.crossings).logCot
  rw [hdim] at hn
  have he' := hform.pulled_form Z.π μ.hom (hh t) (hi t) hn hu hb.le φ (Higgs.KernelForm.generic_of_stalk φ hφ)
  have : IsProper Y.π := IsProjective.isProper Y.π
  obtain ⟨s⟩ := sec i
  let N := logCotangent (μ.hom ≫ Y.π) P.divisor
  let ω : N.Hom N := .id N
  let D := Higgs.Grading.last (Higgs.scalarArrow ω hn)
  obtain ⟨x,_,_,_,_⟩ := hform.stalk (hh t) (hi t)
  have hs' : Function.Surjective (D.contraction x.support) := fun v =>
    ⟨_,Higgs.scalarArrow_contract ω hn _ v⟩
  refine ⟨i,N,D,s.big,trivial,le_rfl,?_,⟨x,D.detects_of_stalk x hs'⟩,
    Or.inr (Or.inl (Nat.one_mul _).le)⟩
  apply Higgs.Grading.TwistedSections.of_qEff (a := d) (b := d-b) _
    (by omega) (by omega) hd'
  rw [div_eq_mul_inv] at he' ⊢
  exact (((Higgs.scalarArrow_det ω hn).pow _).mul (.refl _)).qEff_iff.mpr he'.qEff

/-- A test on the full string. One kernel form of unrestricted positive
degree is allowed per model. Its target line and degree are both local
to that model. The sole numerical inequality concerns the net weight. -/
def PeriodBalance (B : Window J.source J.target X O.ratPt) (hf : IsCoveringMap f)
    (h : J.Laws f L) (A : J.obj.ratPt → Set J.obj.ratPt)
    (q : J.obj.ratPt → J.obj.ratPt → Flag M) : Prop :=
  ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
    (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
  ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
    (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
  ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (c : F → ℕ),
    Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
      ∃ (i : F) (t : J.obj.ratPt) (W : ModSh.{0,0,0} Z.X.𝒪)
        (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) W)
        (d : ℕ) (T : Z.X.Line)
        (φ : Higgs.KernelForm C.contraction.ker.mod (C.rank - dim Y.X) d T),
        Big (K i) ∧ 0 < d ∧ φ (genericPoint Z.X) ≠ 0 ∧
        Higgs.Balance (C.weight ^ d) T ((μ.hom.lineMap (K i)) ^ d) (c i) ∧
        Higgs.ChartComparison (A t) (q t) (dim Y.X) C.contraction
          (fun r x => ∃ (s : X) (y : Z.ratPt), B.obj s = r ∧ y.val = x ∧ μ.pt y = j.pt (B.base s))

/-- Eliminate the numerical test in `PeriodBalance` using a single cut
or the growth estimate from `ModelHiggs` and just one base-twisted form.
The exponent in `PeriodBalance` is `l+1`, independently of `d` and `b`. -/
theorem PeriodBalance.of_slice_forms
    (data : ∀ (Y : SchFT ℂ) [Smooth Y.π] [IsProjective Y.π] [IsIntegral Y.X]
      (j : O ⟶ Y) [IsOpenImmersion j.hom], DenseRange j.hom →
    ∀ (ι : Type) [Fintype ι] (I : ι → Y.X.IdealSheafData), Y.π.SNC I →
      (∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ i, x ∈ (I i).support) →
    ∃ (F : Type) (_ : Finite F) (K : F → Y.X.Line) (l : F → ℕ),
      Higgs.OnModels j (AtlasArc B hf h j) fun Z _ μ D =>
        ∃ (i : F) (t : J.obj.ratPt) (W : ModSh.{0,0,0} Z.X.𝒪)
          (C : Higgs.Grading (logCotangent (μ.hom ≫ Y.π) D) W) (d b : ℕ)
          (φ : Higgs.KernelForm C.contraction.ker.mod (C.rank - dim Y.X) d
            (μ.hom.lineMap (K i) ^ b)),
          Big (K i) ∧ (K i).GloballyGenerated ∧ 0 < l i ∧ 0 < d ∧ l i * (l i+1) * b ≤ d ∧
          (∃ x : Z.X, φ x ≠ 0) ∧ (Higgs.CutSample Z.π C.weight (μ.hom.lineMap (K i)) (l i) ∨
            Higgs.SliceGrowth Z.π C.weight (μ.hom.lineMap (K i)) (l i)) ∧
          Higgs.ChartComparison (A t) (q t) (dim Y.X) C.contraction
            (fun r x => ∃ (s : X) (y : Z.ratPt), B.obj s = r ∧ y.val = x ∧ μ.pt y = j.pt (B.base s))) :
    PeriodBalance B hf h A q := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨F,hF,K,l,test⟩ := data Y j hd ι I hs he
  refine ⟨F,hF,K,fun i => l i + 1,?_⟩
  intro A' hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,t,W,C,d,b,φ,hbig,hgg,hl,hd',hb,⟨x,hφ⟩,hg,hform⟩ := test A' ρ Z w μ hr hc pb hdim P
  have he' := etale_point_of_common_open (𝟙 A') w ρ j μ (by rw [Category.id_comp,hc])
  have : IsProper Z.π := IsProjective.isProper Z.π
  have : IsProper Y.π := IsProjective.isProper Y.π
  have hk : Big (μ.hom.lineMap (K i)) := by
    apply hbig.pull_algebraic μ.hom
    let := μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point he'
    exact Algebra.IsAlgebraic.of_finite _ _
  exact ⟨i,t,W,C,d,_,φ,hbig,hd',Higgs.KernelForm.generic_of_stalk φ hφ,
    Higgs.Balance.of_base_twist (C := C) hk (hgg.pull μ.hom) hl hg hb,hform⟩

/-- The actual estimate is proved on the full string before packaging the
result with the scalar identity on the logarithmic cotangent bundle. -/
theorem RankSections.of_period_balance (hh : ∀ i, ChartHorizontal (A i) (q i))
    (hi : ∀ i, ChartImmersion (A i) (q i)) (data : PeriodBalance B hf h A q) :
    RankSections B hf h := by
  intro Y hsm hp hY j hj hd ι hι I hs he
  obtain ⟨F,hF,K,c,test⟩ := data Y j hd ι I hs he
  refine ⟨F,hF,K,fun i _ => c i + 1,dim Y.X + 1,?_⟩
  intro A' hA ρ hfin het Z hZ hsm' hp' w hw μ hμ hr hc pb hdom hdim P
  obtain ⟨i,t,W,C,d,T,φ,hbig,hd',hφ,hb,hform⟩ := test A' ρ Z w μ hr hc pb hdim P
  have hn := (Higgs.sncn_of_dim P.crossings).logCot
  rw [hdim] at hn
  have he' := etale_point_of_common_open (𝟙 A') w ρ j μ (by rw [Category.id_comp,hc])
  have : IsProper Z.π := IsProjective.isProper Z.π
  have : IsProper Y.π := IsProjective.isProper Y.π
  have hk : Big (μ.hom.lineMap (K i)) := by
    apply hbig.pull_algebraic μ.hom
    let := μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point he'
    exact Algebra.IsAlgebraic.of_finite _ _
  have hpos := hform.big_of_balance Z.π (hh t) (hi t) hn hd' φ hφ hk hb
  have hq := hpos.qEff.of_pow hd'
  let N := logCotangent (μ.hom ≫ Y.π) P.divisor
  let ω : N.Hom N := .id N
  let D := Higgs.Grading.last (Higgs.scalarArrow ω hn)
  obtain ⟨x,_,_,_,_⟩ := hform.stalk (hh t) (hi t)
  have hs' : Function.Surjective (D.contraction x.support) := fun v =>
    ⟨_,Higgs.scalarArrow_contract ω hn _ v⟩
  refine ⟨i,N,D,hbig,trivial,le_rfl,?_,⟨x,D.detects_of_stalk x hs'⟩,
    Or.inr (Or.inl (Nat.one_mul _).le)⟩
  apply Higgs.Grading.TwistedSections.of_qEff (a := c i + 1) (b := 1) _
    (Nat.succ_pos _) Nat.one_pos (by simp)
  rw [pow_one, div_eq_mul_inv]
  rw [div_eq_mul_inv] at hq
  exact (((Higgs.scalarArrow_det ω hn).pow _).mul (.refl _)).qEff_iff.mpr hq

end Models

section Fibre
open Q478.Twelve.PeriodFrames
attribute [local instance] discreteGL discreteGL_spec
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀} {O T : SchFT ℂ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}

/-- Local model comparisons over the specified morphism. The immersion
hypothesis will be used only by the deduction of `LocalSections`. -/
def LocalGrowth (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (v : T ⟶ J.obj) (g : T ⟶ O) : Prop :=
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition), PeriodGrowth B C.covering C.laws A q

theorem LocalSections.of_period_growth {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {v : T ⟶ J.obj} {g : T ⟶ O}
    (d : LocalGrowth G H L J f v g) : LocalSections G H L J f v g := by
  intro B ho hb A q hA hop hconn hdom hq hh hi i₀ C
  exact RankSections.of_period_growth hh hi (d B ho hb A q hA hop hconn hdom hq hh i₀ C)

/-- The original finite Cartesian fibre interface, with the immersion
provided by its caller. No modelwise kernel or generic matrix test. -/
theorem FibreEstimates.of_period_growth {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    (d :
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R) [IsFinite b],
      b ≫ R₀.s = R.s ≫ f.hom → IsPullback b R.t R₀.t f.hom →
      ∀ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
        Nonempty T.X → IsOpenImmersion v.hom → Surjective g.hom → Etale g.hom →
        Smooth O.π → IsQuasiProjective O.π → LocalOrbit J v g →
        IrreducibleSpace O.X → 0 < topologicalKrullDim O.X → DenseRange v.hom →
        LocalGrowth G H L J f v g) : FibreEstimates G H J₀ L := by
  intro R hR J hp ha hn hc hd f hf b hb hs ht O T v g hT hv hsur het sm qp ho hir hpos hden
  exact LocalSections.of_period_growth (d R J hp ha hn hc hd f b hs ht O T v g hT hv hsur het
    sm qp ho hir hpos hden)

/-- Local model comparisons over the specified morphism. The immersion
hypothesis will be used only by the deduction of `LocalSections`. -/
def LocalBalance (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (v : T ⟶ J.obj) (g : T ⟶ O) : Prop :=
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition), PeriodBalance B C.covering C.laws A q

theorem LocalSections.of_period_balance {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {v : T ⟶ J.obj} {g : T ⟶ O}
    (d : LocalBalance G H L J f v g) : LocalSections G H L J f v g := by
  intro B ho hb A q hA hop hconn hdom hq hh hi i₀ C
  exact RankSections.of_period_balance hh hi (d B ho hb A q hA hop hconn hdom hq hh i₀ C)

/-- The original finite Cartesian fibre interface, with the immersion
provided by its caller. No separate kernel sign or uniform rank assumption. -/
theorem FibreEstimates.of_period_balance {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    (d :
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R) [IsFinite b],
      b ≫ R₀.s = R.s ≫ f.hom → IsPullback b R.t R₀.t f.hom →
      ∀ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
        Nonempty T.X → IsOpenImmersion v.hom → Surjective g.hom → Etale g.hom →
        Smooth O.π → IsQuasiProjective O.π → LocalOrbit J v g →
        IrreducibleSpace O.X → 0 < topologicalKrullDim O.X → DenseRange v.hom →
        LocalBalance G H L J f v g) : FibreEstimates G H J₀ L := by
  intro R hR J hp ha hn hc hd f hf b hb hs ht O T v g hT hv hsur het sm qp ho hir hpos hden
  exact LocalSections.of_period_balance (d R J hp ha hn hc hd f b hs ht O T v g hT hv hsur het
    sm qp ho hir hpos hden)

/-- For each frame cover use a period linear system on the base or
an equal-rank column comparison. Both avoid counts on individual models. -/
def LocalExtensions (G H : Type) [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] (L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x)
    (J : ComplexAtlas R) (f : J.obj ⟶ J₀.obj) (v : T ⟶ J.obj) (g : T ⟶ O) : Prop :=
      ∀ (B : Window J.source J.target T.ratPt O.ratPt), B.obj = v.pt → B.base = g.pt →
      ∀ (A : J.obj.ratPt → Set J.obj.ratPt) (q : J.obj.ratPt → J.obj.ratPt → Flag M),
        (∀ i, i ∈ A i) → (∀ i, IsOpen (A i)) → (∀ i, IsConnected (A i)) →
        (∀ i, A i ⊆ f.pt ⁻¹' (L (f.pt i)).dom) → (∀ i, q i = (L (f.pt i)).extend ∘ f.pt) →
        (∀ i, ChartHorizontal (A i) (q i)) →
        ∀ (i₀ : J.obj.ratPt) (C : FrameCover G H (Commutant (J := J) G H A q i₀) A q
          J.source J.target J.identityPt J.composition),
          PeriodExtensions B C.covering C.laws A q ∨ PeriodColumns B C.covering C.laws A q

theorem LocalSections.of_period_extensions {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x} {v : T ⟶ J.obj} {g : T ⟶ O}
    (d : LocalExtensions G H L J f v g) : LocalSections G H L J f v g := by
  intro B ho hb A q hA hop hconn hdom hq hh hi i₀ C
  rcases d B ho hb A q hA hop hconn hdom hq hh i₀ C with he | hc
  · exact RankSections.of_period_extensions hh hi he
  · exact RankSections.of_period_columns hh hi hc

/-- The original finite Cartesian fibre interface, with the immersion
provided by its caller. The choice of test can depend on the frame cover. -/
theorem FibreEstimates.of_period_extensions {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    (d :
  ∀ (R : Atlas (Sp ℂ)) [GroupoidLaws R] (J : ComplexAtlas R), J.base = R.p →
    IsAffine R.U → nnNormal R.U → SaturatedConnected J → 0 < topologicalKrullDim R.U →
    ∀ (f : J.obj ⟶ J₀.obj) [IsFinite f.hom] (b : R.R ⟶ R₀.R) [IsFinite b],
      b ≫ R₀.s = R.s ≫ f.hom → IsPullback b R.t R₀.t f.hom →
      ∀ (O T : SchFT ℂ) (v : T ⟶ J.obj) (g : T ⟶ O),
        Nonempty T.X → IsOpenImmersion v.hom → Surjective g.hom → Etale g.hom →
        Smooth O.π → IsQuasiProjective O.π → LocalOrbit J v g →
        IrreducibleSpace O.X → 0 < topologicalKrullDim O.X → DenseRange v.hom →
        LocalExtensions G H L J f v g) : FibreEstimates G H J₀ L := by
  intro R hR J hp ha hn hc hd f hf b hb hs ht O T v g hT hv hsur het sm qp ho hir hpos hden
  exact LocalSections.of_period_extensions (d R J hp ha hn hc hd f b hs ht O T v g hT hv hsur het
    sm qp ho hir hpos hden)

end Fibre
end Positive.Active
#print axioms Positive.Active.FibreEstimates.of_period_extensions
#print axioms Positive.Active.FibreEstimates.of_period_balance
#print axioms Positive.Active.RankSections.of_period_balance
#print axioms Positive.Active.FibreEstimates.of_period_growth
#print axioms Positive.Active.RankSections.of_period_growth
#print axioms Positive.Active.RankSections.of_period_extensions
#print axioms Positive.Active.PeriodBalance.of_slice_forms
#print axioms Positive.Active.Higgs.KernelForm.generic_of_stalk
#print axioms Positive.Active.Higgs.ChartComparison.pulled_form
#print axioms Positive.Active.Higgs.DegreeLift.graph_mod
#print axioms Positive.Active.Higgs.ChartComparison.big_of_slice_form
#print axioms Positive.Active.Higgs.ChartComparison.big_of_balance
#print axioms Positive.Active.Higgs.ChartComparison.injective
#print axioms Positive.Active.Higgs.Balance.of_slice_cost
#print axioms Positive.Active.Higgs.Balance.of_net_sample
#print axioms Positive.Active.Higgs.SliceGrowth.sample
#print axioms Positive.Active.Higgs.Grading.TwistedSections.of_sample
#print axioms Positive.Active.RankSections.of_period_columns
end
