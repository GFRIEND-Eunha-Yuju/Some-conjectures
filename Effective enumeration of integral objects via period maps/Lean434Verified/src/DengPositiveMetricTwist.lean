import DengGraphMetric
import DengTopMetricFrame

/-! # Removing the flat determinant with its metric

The coordinates of different resolved graph charts need not be compatible with
one real basis. We compare their lowest graph bases in the complexification
of the common real space, then normalize by the actual Gram length. The
remaining transitions are signs. This gives an isometry in every even
degree, not just equality of curvatures on the original sheet. The same
isometry extends uniquely between two adapted markings. On unipotent
curves the even-degree extensions themselves come from a big base line.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open scoped ComplexConjugate TensorProduct
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active.Higgs.Plucker
namespace FullGraph
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M N : Model V} (B : Flag M) (C : Flag N) {W : Type} [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] (a b : V ≃ₗ[ℂ] W)

private def entire : B.fil M.lo ≃ₗ[ℂ] V where
  toFun v := v.val
  invFun v := ⟨B.P M.lo v,B.P_mem _ _⟩
  left_inv v := Subtype.ext (B.P_eq v.property)
  right_inv v := B.P_eq (by rw [B.pos.top]; exact Submodule.mem_top)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def order : Fin (stepRank B M.lo) ≃ Fin (finrank ℂ W) :=
  finCongr (((entire B).trans a).finrank_eq)

/-- The full graph basis, in the common space and a common ordering. -/
def basis : Basis (Fin (finrank ℂ W)) ℂ W :=
  ((finBasis ℂ (B.fil M.lo)).map ((entire B).trans a)).reindex (order B a)

def volume : ℂ := (finBasis ℂ W).det (basis B a)

theorem volume_ne : volume B a ≠ 0 := ((finBasis ℂ W).isUnit_det (basis B a)).ne_zero

variable {B C}
omit [FiniteDimensional ℂ W] in
private theorem basis_change (e : W ≃ₗ[ℂ] W) (h : SameStepRanks B C) (hl : M.lo = N.lo) :
    (basis C b).toMatrix (⇑((basis B a).map e)) =
      (markedChange ((a.trans e).trans b.symm) h B M.lo).submatrix
        (order B a).symm (order B a).symm := by
  ext i j
  rw [Basis.toMatrix_apply, Basis.map_apply, basis, basis, Basis.repr_reindex_apply,
    Basis.reindex_apply, Basis.map_apply, Basis.map_repr, Matrix.submatrix_apply]
  have hij : (order C b).symm i =
      finCongr ((h M.lo).trans (congrArg (stepRank C) hl)) ((order B a).symm i) := by
    apply Fin.ext; rfl
  rw [hij,markedChange,Matrix.of_apply,graphFrame,Flag.graph_self,
    B.P_eq (finBasis ℂ (B.fil M.lo) _).property]
  have hv (p q : ℤ) (hp : p = q) (k : Fin (stepRank C p)) (v : V) :
      (finBasis ℂ (C.fil p)).coord k ⟨C.P p v,C.P_mem p v⟩ =
        (finBasis ℂ (C.fil q)).coord (finCongr (congrArg (stepRank C) hp) k)
          ⟨C.P q v,C.P_mem q v⟩ := by subst q; rfl
  exact (hv M.lo N.lo hl (finCongr (h M.lo) ((order B a).symm i))
    (b.symm (e (a (finBasis ℂ (B.fil M.lo) ((order B a).symm j)))))).symm

/-- The determinant in graph coordinates differs from the ambient determinant
by the quotient of the two chart volumes. -/
theorem volume_change (e : W ≃ₗ[ℂ] W) (h : SameStepRanks B C) (hl : M.lo = N.lo) :
    volume C b * (markedChange ((a.trans e).trans b.symm) h B M.lo).det =
      LinearMap.det e.toLinearMap * volume B a := by
  have hc := (finBasis ℂ W).det_mul_det (basis C b) ((basis B a).map e)
  rw [Basis.det_apply (basis C b),basis_change a b e h hl,Matrix.det_submatrix_equiv_self,
    Basis.coe_map,show ⇑e = ⇑e.toLinearMap from rfl,Basis.det_comp] at hc
  exact hc
end FullGraph
end Positive.Active.Higgs.Plucker

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open PolyDisc Metric LocalFrames Deng Deng.MetricCocycle Deng.AlgebraicBlocks
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top WindowCompletion.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
local notation "Ω" => Off D.boundary.divisor
local notation "𝓘" => r.ResolvedPluckerChart h D

namespace ResolvedPluckerChart
variable {r h D} (I K : r.ResolvedPluckerChart h D) {p : D.Z.ratPt}
omit [IsOpenImmersion j.hom] in
/-- No unitary or orientation condition is imposed on the real coordinates. -/
theorem flatFactor_real (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    FullGraph.volume K.baseFlag K.coord * I.flatFactor K p =
      (LinearMap.det (I.realChange K hi.1 hk.1).toLinearMap : ℝ) *
        FullGraph.volume I.baseFlag I.coord := by
  rw [I.flatFactor_eq K hi hk]
  let e := I.realChange K hi.1 hk.1
  have ht := FullGraph.volume_change I.coord K.coord
    (LinearEquiv.baseChange ℝ ℂ _ _ e) (I.ranks K hi hk) rfl
  rw [← LinearEquiv.coe_det, LinearEquiv.det_baseChange] at ht
  rw [← LinearEquiv.coe_det]
  exact ht

/-- The *squared* metric of the omitted determinant in its graph basis. -/
def flatGram : ℝ := ‖(graphGram I.baseFlag I.baseFlag 0).det‖

omit [IsOpenImmersion j.hom] in
theorem flatGram_pos : 0 < I.flatGram :=
  norm_pos_iff.mpr (graphGram_det_ne I.baseFlag.mem_hood 0)

omit [IsOpenImmersion j.hom] in
theorem metric_split (hi : p ∈ I.domain) : I.metric p = I.flatGram * I.positiveMetric p :=
  pluckerMetric_split (mul_nonneg (show (0 : ℤ) ≤ 2 by decide) (width_nonneg M)) (I.in_graph hi)

omit [IsOpenImmersion j.hom] in
theorem flatGram_glue (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.flatGram = ‖I.flatFactor K p‖ ^ 2 * K.flatGram := by
  have hc := I.metric_glue K hi hk
  rw [I.metric_split hi,K.metric_split hk,I.factor_split K hi hk,norm_mul,mul_pow,
    I.positiveMetric_glue K hi hk] at hc
  apply mul_right_cancel₀ (I.positiveMetric_pos hi).ne'
  rw [I.positiveMetric_glue K hi hk,hc]
  ring

/-- Both the phase in a common determinant coordinate and the chart's own
Gram length matter. These are chart constants, not open-set hypotheses. -/
def flatScale : ℂ :=
  let d := FullGraph.volume I.baseFlag I.coord
  d * ((Real.sqrt I.flatGram / ‖d‖ : ℝ) : ℂ)

omit [IsOpenImmersion j.hom] in
theorem norm_flatScale : ‖I.flatScale‖ = Real.sqrt I.flatGram := by
  have h₀ := norm_pos_iff.mpr (FullGraph.volume_ne I.baseFlag I.coord)
  simp only [flatScale,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.sqrt_nonneg _) h₀.le),mul_div_cancel₀ _ h₀.ne']

omit [IsOpenImmersion j.hom] in
theorem flatScale_ne : I.flatScale ≠ 0 := norm_pos_iff.mp
  (I.norm_flatScale.symm ▸ Real.sqrt_pos.mpr I.flatGram_pos)

private theorem sign_of_real {x y z : ℂ} {t u v : ℝ} (hx : x ≠ 0) (hu : u ≠ 0)
    (he : y * z = (t : ℂ) * x)
    (hn : ‖z * (y * (v : ℂ)) / (x * (u : ℂ))‖ = 1) :
    (z * (y * (v : ℂ)) / (x * (u : ℂ))) ^ 2 = 1 := by
  have hh : z * (y * (v : ℂ)) / (x * (u : ℂ)) = ((t * v / u : ℝ) : ℂ) := by
    rw [← mul_assoc,mul_comm z,he,Complex.ofReal_div,Complex.ofReal_mul]
    have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
    field_simp
  have hc := Complex.mul_conj' (z * (y * (v : ℂ)) / (x * (u : ℂ)))
  rw [hn,Complex.ofReal_one,one_pow,hh,Complex.conj_ofReal] at hc
  rw [hh,sq]; exact hc

omit [IsOpenImmersion j.hom] in
theorem flatFactor_normalized_sq (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    (I.flatFactor K p * K.flatScale / I.flatScale) ^ 2 = 1 := by
  have hn : ‖I.flatFactor K p * K.flatScale / I.flatScale‖ = 1 := by
    rw [norm_div,norm_mul,K.norm_flatScale,I.norm_flatScale,
      div_eq_iff (Real.sqrt_pos.mpr I.flatGram_pos).ne',one_mul,I.flatGram_glue K hi hk,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact sign_of_real (FullGraph.volume_ne I.baseFlag I.coord)
    (div_ne_zero (Real.sqrt_pos.mpr I.flatGram_pos).ne'
      (norm_ne_zero_iff.mpr (FullGraph.volume_ne I.baseFlag I.coord)))
    (I.flatFactor_real K hi hk) hn

omit [IsOpenImmersion j.hom] in
theorem flatFactor_sign (hi : p ∈ I.domain) (hk : p ∈ K.domain) :
    I.flatFactor K p * K.flatScale / I.flatScale = 1 ∨
    I.flatFactor K p * K.flatScale / I.flatScale = -1 := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [I.flatFactor_normalized_sq K hi hk,one_pow]
end ResolvedPluckerChart

/-- The actual flat determinant, still in the unnormalized graph frames. -/
def flatDetCocycle : HolCocycle Ω 𝓘 where
  domain I := Subtype.val ⁻¹' I.domain
  opened I := I.open_domain.preimage continuous_subtype_val
  cover := (r.griffithsCocycle h D).cover
  factor I K p := I.flatFactor K p.val
  hol I K p hi hk := by
    apply RegAt.comp _ regAt_subtype_val
    exact (show HolAt (fun _ : D.Z.ratPt ↦ I.flatFactor K p.val) p.val from regAt_const).congr
      ((I.flatFactor_germ K hi hk).mono fun _ he ↦ he.symm)
  ne I K _ hi hk := I.detProduct_ne K _ hi hk
  cocycle I K T _ hi hk ht := I.detProduct_comp K T _ hi hk ht

def flatDetLine : HolLine Ω := (r.flatDetCocycle h D).line

def flatDetWeight (p : Ω) : ℝ := Real.sqrt (((r.flatDetCocycle h D).anchor p).flatGram)

/-- Unsquared length in the raw trivialization of `positiveLine`. -/
def positiveWeight (p : Ω) : ℝ :=
  Real.sqrt (((r.positiveCocycle h D).anchor p).positiveMetric p.val)

theorem flatDetWeight_pos (p : Ω) : 0 < r.flatDetWeight h D p :=
  Real.sqrt_pos.mpr (ResolvedPluckerChart.flatGram_pos _)

theorem positiveWeight_pos (p : Ω) : 0 < r.positiveWeight h D p :=
  Real.sqrt_pos.mpr (((r.positiveCocycle h D).anchor p).positiveMetric_pos
    ((r.positiveCocycle h D).mem_anchor p))

theorem flatDetWeight_frame (I : 𝓘) (p : Ω) (hi : p.val ∈ I.domain) :
    MetricCocycle.length (r.flatDetWeight h D) ((r.flatDetCocycle h D).frame I) p =
      ‖I.flatScale‖ := by
  let C := r.flatDetCocycle h D
  have hp : p ∈ C.domain I := hi
  rw [MetricCocycle.length,C.value_frame hp,I.norm_flatScale,I.flatGram_glue (C.anchor p) hi
    (C.mem_anchor p),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem positiveWeight_sq (I : 𝓘) (p : Ω) (hi : p.val ∈ I.domain) :
    I.positiveMetric p.val =
      (MetricCocycle.length (r.positiveWeight h D) ((r.positiveCocycle h D).frame I) p)^2 := by
  let C := r.positiveCocycle h D
  have hp := (C.anchor p).positiveMetric_pos (C.mem_anchor p)
  have hI : p ∈ C.domain I := hi
  rw [MetricCocycle.length,mul_pow,positiveWeight,Real.sq_sqrt hp.le,C.value_frame hI]
  exact I.positiveMetric_glue _ hi (C.mem_anchor p)
end SelectedFrame.Restriction
end Positive.Active

namespace Positive.Active.Deng.MetricCocycle
section Metric
variable {X : Type} [TopologicalSpace X] [Plots X]
  {L N T B : HolLine X} {w v u z : X → ℝ}

/-- The scalar is a unit of the *raw* sheaf giving an analytic isomorphism;
weights are lengths, not squared lengths. No continuity of a raw gauge. -/
def IsometricLine (L : HolLine X) (w : X → ℝ) (N : HolLine X) (v : X → ℝ) : Prop :=
  ∃ t : (HolSheaf X).Rawˣ, LineBundle.principal (HolSheaf X) t * L = N ∧
    ∀ p, ‖vals t.val p‖ * v p = w p

namespace IsometricLine

theorem iso (e : IsometricLine L w N v) : L.Isomorphic N :=
  ⟨e.choose,e.choose_spec.1⟩

theorem symm (e : IsometricLine L w N v) : IsometricLine N v L w := by
  obtain ⟨t,ht,he⟩ := e
  refine ⟨t⁻¹,by rw [map_inv,← ht,inv_mul_cancel_left],fun p ↦ ?_⟩
  rw [vals_inv,Pi.inv_apply,norm_inv,← he,inv_mul_cancel_left₀ (norm_ne_zero_iff.mpr (vals_ne t p))]

theorem trans (e : IsometricLine L w N v) (f : IsometricLine N v T u) :
    IsometricLine L w T u := by
  obtain ⟨t,ht,he⟩ := e
  obtain ⟨s,hs,hf⟩ := f
  refine ⟨t * s,by rw [map_mul,mul_comm _ (LineBundle.principal _ s),mul_assoc,ht,hs],fun p ↦ ?_⟩
  rw [Units.val_mul,map_mul,Pi.mul_apply,norm_mul,mul_assoc,hf,he]

theorem pow (e : IsometricLine L w N v) (k : ℕ) : IsometricLine (L^k) (w^k) (N^k) (v^k) := by
  obtain ⟨t,ht,he⟩ := e
  refine ⟨t^k,by rw [map_pow,← mul_pow,ht],fun p ↦ ?_⟩
  simp only [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,norm_pow,← mul_pow,he]

theorem tensor_right (e : IsometricLine L w N v) (B : HolLine X) (z : X → ℝ) :
    IsometricLine (L * B) (w * z) (N * B) (v * z) := by
  obtain ⟨t,ht,he⟩ := e
  refine ⟨t,by rw [← mul_assoc,ht],fun p ↦ ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,← mul_assoc,he]

theorem odd_of_square (e : IsometricLine L w (N * T) (v * u))
    (f : IsometricLine (N^2) (v^2) 1 1) (k : ℕ) :
    IsometricLine (L^(2*k+1)) (w^(2*k+1)) (N * T^(2*k+1)) (v * u^(2*k+1)) := by
  have he := e.pow (2*k+1)
  rw [mul_pow,mul_pow,pow_succ N,pow_succ v,mul_assoc,mul_assoc] at he
  have hf := (f.pow k).tensor_right (N * T^(2*k+1)) (v * u^(2*k+1))
  rw [← pow_mul,← pow_mul,one_pow,one_pow,one_mul,one_mul] at hf
  exact he.trans hf

/-- Equality of the lengths of corresponding frames is tested on each chart. -/
theorem of_frames {ι : Type*} (V : ι → Set X) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, ∃ i, x ∈ V i) (s t : ι → (HolSheaf X).Rawˣ)
    (hs : ∀ i x, x ∈ V i → L.RegAt x (s i)) (ht : ∀ i x, x ∈ V i → N.RegAt x (t i))
    (he : ∀ i j x, x ∈ V i → x ∈ V j →
      vals (s i).val x / vals (s j).val x = vals (t i).val x / vals (t j).val x)
    (hm : ∀ i x, x ∈ V i → ‖vals (s i).val x‖ * w x = ‖vals (t i).val x‖ * v x) :
    ∃ g : (HolSheaf X).Rawˣ, LineBundle.principal (HolSheaf X) g * L = N ∧
      (∀ p, ‖vals g.val p‖ * v p = w p) ∧
      ∀ i p, p ∈ V i → vals g.val p * vals (s i).val p = vals (t i).val p := by
  obtain ⟨g,hg,hh⟩ := match_frames L N V ho hc s t hs ht he
  refine ⟨g,hg,fun p ↦ ?_,hh⟩
  obtain ⟨i,hi⟩ := hc p
  apply mul_left_cancel₀ (norm_ne_zero_iff.mpr (vals_ne (s i) p))
  rw [hm i p hi,← hh i p hi,norm_mul,← mul_assoc,mul_comm _ ‖vals g.val p‖]

private theorem contract_norm {x y : ℂ} {a b c : ℝ} (hx : ‖x‖ * (a * b) = c)
    (hy : ‖y‖ * a^2 = 1) : ‖y⁻¹ * x^2‖ * b^2 = c^2 := by
  have h : ‖y‖⁻¹ = a^2 := inv_eq_of_mul_eq_one_right hy
  rw [norm_mul,norm_inv,norm_pow,h,← hx]
  ring

private theorem contract_coord {x y z b t d : ℂ} (hx : x * z = b * t)
    (hy : y = (d^2)⁻¹ * b^2) (hb : b ≠ 0) : y⁻¹ * x^2 * z^2 = d^2 * t^2 := by
  rw [mul_assoc,← mul_pow,hx,mul_pow,hy,mul_inv,inv_inv,mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ hb)]

/-- Divide the squared splitting by the given unit frame of the squared
factor, retaining its chartwise scalar, not just the isomorphism class. -/
theorem contract_square {ι : Type*} {V : ι → Set X}
    (s b a : ι → (HolSheaf X).Rawˣ) (d : ι → ℂ)
    (hs : ∃ t : (HolSheaf X).Rawˣ, LineBundle.principal (HolSheaf X) t * L = N * T ∧
      (∀ p, ‖vals t.val p‖ * (v * z) p = w p) ∧
      ∀ i p, p ∈ V i → vals t.val p * vals (s i).val p = vals (b i * a i).val p)
    (hb : ∃ u : (HolSheaf X).Rawˣ, (N^2).Reg u ∧ (∀ p, ‖vals u.val p‖ * (v p)^2 = 1) ∧
      ∀ i p, p ∈ V i → vals u.val p = ((d i)^2)⁻¹ * vals (b i).val p ^ 2) :
    ∃ q : (HolSheaf X).Rawˣ, LineBundle.principal (HolSheaf X) q * L^2 = T^2 ∧
      (∀ p, ‖vals q.val p‖ * (z p)^2 = (w p)^2) ∧
      ∀ i p, p ∈ V i → vals q.val p * vals (s i).val p ^ 2 = (d i)^2 * vals (a i).val p ^ 2 := by
  obtain ⟨t,ht,he,hframe⟩ := hs
  obtain ⟨u,hu,hu',hsq⟩ := hb
  have heq : LineBundle.principal (HolSheaf X) u * 1 = N^2 := by
    apply LineBundle.principal_mul_eq_iff.mpr
    rwa [div_one]
  rw [mul_one] at heq
  refine ⟨u⁻¹ * t^2,?_,fun p ↦ ?_,fun I p hi ↦ ?_⟩
  · rw [map_mul,map_inv,map_pow,mul_assoc,← mul_pow,ht,mul_pow,heq,inv_mul_cancel_left]
  · simp only [Units.val_mul,vals_inv,Units.val_pow_eq_pow_val,map_mul,map_pow,Pi.mul_apply,
      Pi.inv_apply,Pi.pow_apply]
    exact contract_norm (he p) (hu' p)
  · have hc := hframe I p hi
    rw [Units.val_mul,map_mul,Pi.mul_apply] at hc
    simp only [Units.val_mul,vals_inv,Units.val_pow_eq_pow_val,map_mul,map_pow,Pi.mul_apply,
      Pi.inv_apply,Pi.pow_apply]
    exact contract_coord hc (hsq I p hi) (vals_ne _ _)

end IsometricLine
end Metric

namespace IsometricLine
open AlgebraicBlocks
variable {Y : SchFT ℂ} {D : Set Y.X} {L N : HolLine (Off D)} {w v : Off D → ℝ}
  {A : Y.X.Line} {T : HolLine Y.ratPt}

theorem length_tensor (s t : (HolSheaf (Off D)).Rawˣ) (w v : Off D → ℝ) (p : Off D) :
    ‖vals (s * t).val p‖ * (w * v) p = length w s p * length v t p := by
  simp only [length,Units.val_mul,map_mul,Pi.mul_apply,norm_mul]
  exact mul_mul_mul_comm _ _ _ _

private theorem length_mul {t : (HolSheaf (Off D)).Rawˣ}
    (ht : ∀ p, ‖vals t.val p‖ * v p = w p) (s : (HolSheaf (Off D)).Rawˣ) :
    length v (t * s) = length w s := by
  funext p
  rw [length,length,Units.val_mul,map_mul,Pi.mul_apply,norm_mul,mul_comm _ ‖vals s.val p‖,
    mul_assoc,ht]

/-- Keep the compact line, every local compact frame and the actual estimates;
only multiply the comparison on the open by the isometry. -/
theorem presents {t : (HolSheaf (Off D)).Rawˣ}
    (ht : LineBundle.principal (HolSheaf (Off D)) t * L = N)
    (he : ∀ p, ‖vals t.val p‖ * v p = w p) {f : Off D → ℂ}
    {P : Set Y.ratPt → (Off D → ℝ) → Prop}
    (h : Presents D L A f (fun V s ↦ P V (length w s))) :
    Presents D N A (vals t.val * f) (fun V s ↦ P V (length v s)) := by
  intro y
  obtain ⟨V,a,s,ho,hy,ha,hs,hg⟩ := h y
  refine ⟨V,a,t * s,ho,hy,ha,?_,?_⟩
  · intro p hp
    refine ⟨?_,?_⟩
    · rw [← ht]
      exact LineBundle.regAt_principal_mul.mpr (hs p hp).1
    · rw [Units.val_mul,map_mul,Pi.mul_apply,(hs p hp).2,Pi.mul_apply,mul_assoc]
  · change P V (length v (t * s))
    rwa [length_mul he]

/-- For two specified adapted markings, extend the *given* isometry, not
merely some isomorphism of the compact lines. The inverse extends too. -/
theorem extend (hD : SNC Y.π D) (hv : ∀ p, 0 < v p) {t : (HolSheaf (Off D)).Rawˣ}
    (ht : LineBundle.principal (HolSheaf (Off D)) t * L = N)
    (he : ∀ p, ‖vals t.val p‖ * v p = w p) {B : Y.X.Line} {f g : Off D → ℂ}
    (hf : Presents D L A f (fun V s ↦ Adapted D V (length w s)))
    (hg : Presents D N B g (fun V s ↦ Adapted D V (length v s))) :
    ∃! u : (HolSheaf Y.ratPt).Rawˣ,
      LineBundle.principal (HolSheaf Y.ratPt) u * Y.holLine cxPt A = Y.holLine cxPt B ∧
      ∀ p : Off D, vals u.val p.val = vals t.val p * f p / g p := by
  have hp := presents ht he (P := Adapted D) hf
  obtain ⟨s,⟨hs,hs'⟩,huniq⟩ := Presents.compare hD hv hp.upper hg
  obtain ⟨r,⟨hr,hr'⟩,-⟩ := Presents.compare hD hv hg.upper hp
  have hsr := hs.mul hr
  rw [← map_mul,div_mul_div_cancel,div_self',map_one] at hsr
  have hone : s * r = 1 := by
    apply ProlongSection.ext hD _ hsr (LineBundle.reg_one _)
    intro p
    rw [map_mul,map_one,Pi.mul_apply,Pi.one_apply,hs',hr',div_mul_div_cancel₀ (hg.ne p),
      div_self (hp.ne p)]
  let u : (HolSheaf Y.ratPt).Rawˣ := ⟨s,r,hone,(mul_comm r s).trans hone⟩
  rw [map_div] at hs
  refine ⟨u,⟨LineBundle.principal_mul_eq_iff.mpr hs,hs'⟩,?_⟩
  rintro b ⟨hb,hb'⟩
  apply Units.ext
  apply huniq b.val
  rw [map_div]
  exact ⟨LineBundle.principal_mul_eq_iff.mp hb,hb'⟩

/-- Extend all powers of a specified squared comparison. The formula uses
ordinary coordinates on each frame domain; it does not choose a lift of
the sign. Neither of the two given markings is assumed multiplicative. -/
theorem extend_square (hD : SNC Y.π D) (hv : ∀ p, 0 < v p)
    {ι : Type*} {V : ι → Set (Off D)} (cover : ∀ p, ∃ i, p ∈ V i)
    (s a : ι → (HolSheaf (Off D)).Rawˣ) (d : ι → ℂ)
    (hsq : ∃ t : (HolSheaf (Off D)).Rawˣ, LineBundle.principal (HolSheaf (Off D)) t * L^2 = N^2 ∧
      (∀ p, ‖vals t.val p‖ * (v p)^2 = (w p)^2) ∧
      ∀ i p, p ∈ V i → vals t.val p * vals (s i).val p ^ 2 = (d i)^2 * vals (a i).val p ^ 2)
    (k : ℕ) {B : Y.X.Line} {f g : Off D → ℂ}
    (hf : Presents D (L^(2*k)) A f (fun U b ↦ Adapted D U (length (w^(2*k)) b)))
    (hg : Presents D (N^(2*k)) B g (fun U b ↦ Adapted D U (length (v^(2*k)) b))) :
    ∃! u : (HolSheaf Y.ratPt).Rawˣ,
      LineBundle.principal (HolSheaf Y.ratPt) u * Y.holLine cxPt A = Y.holLine cxPt B ∧
      ∀ i (p : Off D), p ∈ V i → vals u.val p.val =
        (d i ^ (2*k) * vals (a i).val p ^ (2*k) / vals (s i).val p ^ (2*k)) * f p / g p := by
  obtain ⟨t,ht,he,hframe⟩ := hsq
  have ht' : LineBundle.principal (HolSheaf (Off D)) (t^k) * L^(2*k) = N^(2*k) := by
    rw [map_pow,pow_mul,← mul_pow,ht,pow_mul]
  have he' (p : Off D) : ‖vals (t^k).val p‖ * (v^(2*k)) p = (w^(2*k)) p := by
    rw [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,norm_pow,Pi.pow_apply,Pi.pow_apply,
      pow_mul,← mul_pow,he,pow_mul]
  obtain ⟨u,⟨hu,hu'⟩,huniq⟩ := extend hD (fun p ↦ pow_pos (hv p) (2*k)) ht' he' hf hg
  have hc (i : ι) (p : Off D) (hi : p ∈ V i) : vals (t^k).val p * f p / g p =
      (d i ^ (2*k) * vals (a i).val p ^ (2*k) / vals (s i).val p ^ (2*k)) * f p / g p := by
    have hj : vals t.val p ^ k * vals (s i).val p ^ (2*k) =
        d i ^ (2*k) * vals (a i).val p ^ (2*k) := by
      rw [pow_mul,← mul_pow,hframe i p hi,mul_pow,pow_mul,pow_mul]
    rw [Units.val_pow_eq_pow_val,map_pow,Pi.pow_apply,← hj,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (vals_ne _ _))]
  refine ⟨u,⟨hu,fun i p hi ↦ (hu' p).trans (hc i p hi)⟩,?_⟩
  rintro b ⟨hb,hh⟩
  apply huniq b
  refine ⟨hb,fun p ↦ ?_⟩
  obtain ⟨i,hi⟩ := cover p
  exact (hh i p hi).trans (hc i p hi).symm

theorem prolongs (e : IsometricLine L w N v) (h : Prolongs D L w A) : Prolongs D N v A := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨t,ht,he⟩ := e
  exact ⟨_,presents ht he (P := Adapted D) hf⟩

theorem prolongs_iff (e : IsometricLine L w N v) :
    Prolongs D L w A ↔ Prolongs D N v A := ⟨e.prolongs,e.symm.prolongs⟩

theorem lowerFrames (e : IsometricLine L w N v) (h : LowerFrames D L w T) :
    LowerFrames D N v T := by
  obtain ⟨t,ht,he⟩ := e
  obtain ⟨f,hf⟩ := h
  refine ⟨vals t.val * f,fun y ↦ ?_⟩
  obtain ⟨V,a,s,ho,hy,ha,hs,hg⟩ := hf y
  refine ⟨V,a,t * s,ho,hy,ha,?_,?_⟩
  · intro p hp
    refine ⟨?_,?_⟩
    · rw [← ht]
      exact LineBundle.regAt_principal_mul.mpr (hs p hp).1
    · rw [Units.val_mul,map_mul,Pi.mul_apply,(hs p hp).2,Pi.mul_apply,mul_assoc]
  · rwa [length_mul he]

theorem lowerFrames_iff (e : IsometricLine L w N v) :
    LowerFrames D L w T ↔ LowerFrames D N v T := ⟨e.lowerFrames,e.symm.lowerFrames⟩
end IsometricLine
end Positive.Active.Deng.MetricCocycle

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
open PolyDisc Metric LocalFrames Deng Deng.MetricCocycle Deng.AlgebraicBlocks
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top WindowCompletion.inc
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
variable {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m n : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
local notation "Ω" => Off D.boundary.divisor
local notation "𝓘" => r.ResolvedPluckerChart h D

/-- An actual global holomorphic generator of the square with length one.
The coefficients are the inverse squares of the normalized chart volumes. -/
theorem flatDet_unit_square :
    ∃ u : (HolSheaf Ω).Rawˣ, ((r.flatDetLine h D)^2).Reg u ∧
      (∀ p : Ω, ‖vals u.val p‖ * (r.flatDetWeight h D p)^2 = 1) ∧
      ∀ (I : 𝓘) (p : Ω), p.val ∈ I.domain →
        vals u.val p = (I.flatScale^2)⁻¹ * vals ((r.flatDetCocycle h D).frame I).val p ^ 2 := by
  let C := r.flatDetCocycle h D
  obtain ⟨u,hu,he⟩ := C.power_frame 2 isOpen_univ (fun I _ ↦ (I.flatScale^2)⁻¹)
    (fun I _ _ _ ↦ ⟨regAt_const,inv_ne_zero (pow_ne_zero 2 I.flatScale_ne)⟩) (by
      intro I K p _ hi hk
      have hh := I.flatFactor_normalized_sq K hi hk
      rw [div_pow,mul_pow,div_eq_iff (pow_ne_zero _ I.flatScale_ne),one_mul] at hh
      change (I.flatScale^2)⁻¹ * I.flatFactor K p.val ^ 2 = (K.flatScale^2)⁻¹
      rw [← hh,mul_inv, mul_comm _ (I.flatFactor K p.val ^ 2),← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ (show I.flatFactor K p.val ≠ 0 from C.ne I K p hi hk)),
        one_mul])
  refine ⟨u,fun p ↦ hu p trivial,fun p ↦ ?_,fun I p hi ↦ he I p trivial hi⟩
  obtain ⟨I,hi⟩ := C.cover p
  have hl := r.flatDetWeight_frame h D I p hi
  rw [he I p trivial hi,norm_mul,norm_inv,norm_pow,norm_pow,mul_assoc,← mul_pow]
  unfold MetricCocycle.length at hl
  rw [hl,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr I.flatScale_ne))]

/-- The residual twist has order dividing two, even as a metrized line. -/
theorem flatDet_square :
    IsometricLine (r.flatDetLine h D ^ 2) (r.flatDetWeight h D ^ 2) 1 1 := by
  obtain ⟨u,hu,he,-⟩ := r.flatDet_unit_square h D
  apply IsometricLine.symm
  refine ⟨u,LineBundle.principal_mul_eq_iff.mpr ?_,he⟩
  rwa [div_one]

section Resolved
variable (W : WindowCompletion P.O)
  (T : SheetModel π W.j (AtlasArc F.B F.C.covering F.C.laws W.j) m)
local notation "Δ" => T.boundary.divisor
local notation "𝓖" => r.griffithsCocycle h T
local notation "𝓕" => r.flatDetCocycle h T
local notation "G₀" => r.griffithsLine h T
local notation "F₀" => r.flatDetLine h T
local notation "P₀" => r.positiveLine h T
local notation "g₀" => r.resolvedWeight h W T
local notation "f₀" => r.flatDetWeight h T
local notation "p₀" => r.positiveWeight h T
attribute [local instance] SheetModel.integral SheetModel.smooth SheetModel.proj

/-- On the whole resolved complement, including the omitted components,
the all-step line is the tensor product with the *metric* flat determinant. -/
theorem griffiths_positive_split_frames :
    ∃ t : (HolSheaf (Off Δ)).Rawˣ, LineBundle.principal (HolSheaf (Off Δ)) t * G₀ = F₀ * P₀ ∧
      (∀ p, ‖vals t.val p‖ * (f₀ * p₀) p = g₀ p) ∧
      ∀ (I : r.ResolvedPluckerChart h T) (p : Off Δ), p.val ∈ I.domain →
        vals t.val p * vals ((𝓖).frame I).val p =
          vals ((𝓕).frame I * (r.positiveCocycle h T).frame I).val p := by
  let C := 𝓖
  let B := 𝓕
  let H := r.positiveCocycle h T
  refine IsometricLine.of_frames (L := G₀) (N := F₀ * P₀) (w := g₀) (v := f₀ * p₀) C.domain C.opened C.cover C.frame
    (fun I ↦ B.frame I * H.frame I) (fun _ _ hi ↦ C.regular hi) ?_ ?_ ?_
  · intro I p hi
    have hb : p ∈ B.domain I := hi
    have hh : p ∈ H.domain I := hi
    exact (B.regular hb).mul (H.regular hh)
  · intro I K p hi hk
    have h₁ : p ∈ B.domain I := hi
    have h₂ : p ∈ B.domain K := hk
    have h₃ : p ∈ H.domain I := hi
    have h₄ : p ∈ H.domain K := hk
    have hfac : C.factor I K p = B.factor I K p * H.factor I K p := I.factor_split K hi hk
    simp only [Units.val_mul,map_mul,Pi.mul_apply,C.transition hi hk,B.transition h₁ h₂,
      H.transition h₃ h₄,hfac]
    rw [mul_div_cancel_right₀ _ (vals_ne _ _),mul_mul_mul_comm (B.factor I K p),
      mul_div_cancel_right₀ _ (mul_ne_zero (vals_ne _ _) (vals_ne _ _))]
  · intro I p hi
    have hg := r.resolvedWeight_sq h W T I p hi
    have hp := r.positiveWeight_sq h T I p hi
    have hf := r.flatDetWeight_frame h T I p hi
    rw [I.metric_split hi,hp,← Real.sq_sqrt I.flatGram_pos.le,← I.norm_flatScale,← hf,
      ← mul_pow] at hg
    refine Eq.trans ?_ (IsometricLine.length_tensor (B.frame I) (H.frame I) f₀ p₀ p).symm
    have h₁ := r.resolvedWeight_pos h W T p
    have h₂ := r.flatDetWeight_pos h T p
    have h₃ := r.positiveWeight_pos h T p
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) h₁.le) (show 0 ≤
        MetricCocycle.length f₀ (B.frame I) p * MetricCocycle.length p₀ (H.frame I) p from
          mul_nonneg (mul_nonneg (norm_nonneg _) h₂.le) (mul_nonneg (norm_nonneg _) h₃.le))).mp
    exact hg.symm

theorem griffiths_positive_split : IsometricLine G₀ g₀ (F₀ * P₀) (f₀ * p₀) := by
  obtain ⟨t,ht,he,-⟩ := r.griffiths_positive_split_frames h W T
  exact ⟨t,ht,he⟩

/-- The squared isometry sends the full graph frame to the square of the
positive graph frame times the square of the normalized chart volume.
This fixes its scalar, including its phase, on every connected component. -/
theorem griffiths_positive_square_frames :
    ∃ t : (HolSheaf (Off Δ)).Rawˣ, LineBundle.principal (HolSheaf (Off Δ)) t * G₀^2 = P₀^2 ∧
      (∀ p, ‖vals t.val p‖ * (p₀ p)^2 = (g₀ p)^2) ∧
      ∀ (I : r.ResolvedPluckerChart h T) (p : Off Δ), p.val ∈ I.domain →
        vals t.val p * vals ((𝓖).frame I).val p ^ 2 =
          I.flatScale^2 * vals ((r.positiveCocycle h T).frame I).val p ^ 2 :=
  IsometricLine.contract_square (V := fun I : r.ResolvedPluckerChart h T ↦
    {p : Off Δ | p.val ∈ I.domain}) (L := G₀) (N := F₀) (T := P₀)
    (w := g₀) (v := f₀) (z := p₀) (𝓖).frame (𝓕).frame (r.positiveCocycle h T).frame
    (fun I ↦ I.flatScale) (r.griffiths_positive_split_frames h W T) (r.flatDet_unit_square h T)

/-- The sign twist disappears after squaring *before* prolongation. -/
theorem griffiths_positive_square : IsometricLine (G₀^2) (g₀^2) (P₀^2) (p₀^2) := by
  obtain ⟨t,ht,he,-⟩ := r.griffiths_positive_square_frames h W T
  exact ⟨t,ht,he⟩

theorem griffiths_positive_even (k : ℕ) :
    IsometricLine (G₀^(2*k)) (g₀^(2*k)) (P₀^(2*k)) (p₀^(2*k)) := by
  simp only [pow_mul]
  exact (r.griffiths_positive_square h W T).pow k

/-- In odd degree there is still a single sign line, not a claimed trivialization. -/
theorem griffiths_positive_odd (k : ℕ) :
    IsometricLine (G₀^(2*k+1)) (g₀^(2*k+1)) (F₀ * P₀^(2*k+1)) (f₀ * p₀^(2*k+1)) := by
  exact IsometricLine.odd_of_square (r.griffiths_positive_split h W T) (r.flatDet_square h T) k

/-- The identical algebraic line works on both sides. In particular no
boundary divisor, or power of a preexisting prolongation, was inserted. -/
theorem markedTop_iff_positive (k : ℕ) (N : T.Z.X.Line) :
    r.MarkedTop h W T (2*k) N ↔ Prolongs Δ (P₀^(2*k)) (p₀^(2*k)) N :=
  (r.griffiths_positive_even h W T k).prolongs_iff

theorem lowerFrames_iff_positive (k : ℕ) (U : HolLine T.Z.ratPt) :
    LowerFrames Δ (G₀^(2*k)) (g₀^(2*k)) U ↔ LowerFrames Δ (P₀^(2*k)) (p₀^(2*k)) U :=
  (r.griffiths_positive_even h W T k).lowerFrames_iff

theorem markedTop_iff_positive_odd (k : ℕ) (N : T.Z.X.Line) :
    r.MarkedTop h W T (2*k+1) N ↔
      Prolongs Δ (F₀ * P₀^(2*k+1)) (f₀ * p₀^(2*k+1)) N :=
  (r.griffiths_positive_odd h W T k).prolongs_iff

theorem lowerFrames_iff_positive_odd (k : ℕ) (U : HolLine T.Z.ratPt) :
    LowerFrames Δ (G₀^(2*k+1)) (g₀^(2*k+1)) U ↔
      LowerFrames Δ (F₀ * P₀^(2*k+1)) (f₀ * p₀^(2*k+1)) U :=
  (r.griffiths_positive_odd h W T k).lowerFrames_iff

/-- On two independently marked compact lines there is exactly one
analytic isomorphism extending the normalized comparison. Its restriction
is specified using the actual graph frames, not an existential open unit. -/
theorem positive_extension_marked {k : ℕ} {A B : T.Z.X.Line} {f g : Off Δ → ℂ}
    (hf : Presents Δ (G₀^(2*k)) A f (fun U b ↦ Adapted Δ U (MetricCocycle.length (g₀^(2*k)) b)))
    (hg : Presents Δ (P₀^(2*k)) B g (fun U b ↦ Adapted Δ U (MetricCocycle.length (p₀^(2*k)) b))) :
    ∃! u : (HolSheaf T.Z.ratPt).Rawˣ,
      LineBundle.principal (HolSheaf T.Z.ratPt) u * T.Z.holLine cxPt A = T.Z.holLine cxPt B ∧
      ∀ (I : r.ResolvedPluckerChart h T) (p : Off Δ), p.val ∈ I.domain → vals u.val p.val =
        (I.flatScale ^ (2*k) * vals ((r.positiveCocycle h T).frame I).val p ^ (2*k) /
          vals ((𝓖).frame I).val p ^ (2*k)) * f p / g p :=
  IsometricLine.extend_square (V := fun I : r.ResolvedPluckerChart h T ↦
    {p : Off Δ | p.val ∈ I.domain}) (L := G₀) (N := P₀) (w := g₀) T.active_snc
    (r.positiveWeight_pos h T) (𝓖).cover (𝓖).frame (r.positiveCocycle h T).frame
    (fun I ↦ I.flatScale) (r.griffiths_positive_square_frames h W T) k hf hg

/-- Independently chosen adapted models are isomorphic on the compactification. -/
theorem positive_extension_iso {k : ℕ} {N B : T.Z.X.Line} (ha : r.MarkedTop h W T (2*k) N)
    (hb : Prolongs Δ (P₀^(2*k)) (p₀^(2*k)) B) : N.Isomorphic B :=
  Prolongs.unique T.active_snc (fun p ↦ pow_pos (r.positiveWeight_pos h T p) (2*k))
    ((r.markedTop_iff_positive h W T k N).mp ha) hb

/-- A test for an arbitrary analytic top using the all-step extension and the
positive-step metric. Vanishing is permitted only on the removed boundary. -/
theorem positive_lowerFrames_iff_section {k : ℕ} {N : T.Z.X.Line}
    (ha : r.MarkedTop h W T (2*k) N) (U : HolLine T.Z.ratPt) :
    LowerFrames Δ (P₀^(2*k)) (p₀^(2*k)) U ↔
      ∃ s, (U / T.Z.holLine cxPt N).Reg s ∧ ∀ p : Off Δ, vals s p.val ≠ 0 :=
  (r.lowerFrames_iff_positive h W T k U).symm.trans
    (lowerFrames_iff_section T.active_snc (fun p ↦ pow_pos (r.resolvedWeight_pos h W T p) _) ha)

/-- The actual log gauges upstairs suffice in every even degree. -/
theorem positive_frames_of_gauge (hg : r.griffithsLogGauge h T) (k : ℕ) :
    ∃ N, r.MarkedTop h W T (2*k) N ∧ Prolongs Δ (P₀^(2*k)) (p₀^(2*k)) N ∧
      ∀ d : ℕ, LowerFrames Δ (P₀^(2*k)) (p₀^(2*k))
        (T.Z.holLine cxPt (N * boundaryLine Δ ^ d)) := by
  obtain ⟨N,ha⟩ := r.markedTop_of_gauge h W T hg (2*k)
  have hb := (r.markedTop_iff_positive h W T k N).mp ha
  exact ⟨N,ha,hb,lowerFrames_boundary_pow T.active_snc hb⟩

end Resolved
end SelectedFrame.Restriction
end Positive.Active

open Scheme.IdealSheafData OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization PureFrameTate
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction GriffithsPatch
  Deng.MetricCocycle Deng.AlgebraicBlocks
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q)
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "P₁" => X.r.positiveLine h X.T.B
local notation "w₁" => X.r.positiveWeight h X.T.B
local notation "μ₁" => X.T.B.μ

/-- The top test used in descent can be carried out entirely with the
positive-step metric. No identification on the boundary is required. -/
theorem positive_topFrames_iff (T : AnalyticGrading (Y := Z₁) D₁ l) (k : ℕ) :
    X.TopFrames h T (2*k) ↔ LowerFrames D₁ ((P₁)^(2*k)) ((w₁)^(2*k)) T.top :=
  X.r.lowerFrames_iff_positive h X.W X.T.B k T.top

/-- A section of the quotient, not a top marking, supplies all the
algebraic blocks and the comparison of their adjacent arrows. -/
def positiveBlocks_of_section {k : ℕ} (T : AnalyticGrading (Y := Z₁) D₁ l)
    {N : (Z₁).X.Line} (hp : Prolongs D₁ ((P₁)^(2*k)) ((w₁)^(2*k)) N)
    {s : (HolSheaf (Z₁).ratPt).Raw} (hs : (T.top / (Z₁).holLine cxPt N).Reg s)
    (hne : ∀ p : Off D₁, vals s p.val ≠ 0) :
    Σ B : X.MarkedGrading h (2*k), X.BlockComparison h T B :=
  X.algebraicBlocks h T ((X.positive_topFrames_iff h T k).mpr
    (LowerFrames.of_section X.T.B.active_snc hp hs hne))

/-- Even without an estimate upstairs, a balanced model downstairs
identifies every existing adapted positive-step model on the compact sheet. -/
theorem positive_balanced_pullback {k : ℕ} {A : X.W.T.X.Line} (ha : BalancedPower h X.W (2*k) A) :
    (IsClosed ((μ₁).hom ⁻¹' X.W.edge \ D₁) →
      Prolongs D₁ ((P₁)^(2*k)) ((w₁)^(2*k)) ((μ₁).hom.lineMap A)) ∧
    ∀ N, Prolongs D₁ ((P₁)^(2*k)) ((w₁)^(2*k)) N → N.Isomorphic ((μ₁).hom.lineMap A) := by
  obtain ⟨he,hi⟩ := X.balanced_pullback h ha
  exact ⟨fun hc ↦ (X.r.markedTop_iff_positive h X.W X.T.B k _).mp (he hc),
    fun N hn ↦ hi N ((X.r.markedTop_iff_positive h X.W X.T.B k N).mpr hn)⟩

variable {d : ℕ} {a : Cn d ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)}

/-- On curves with unipotent normal monodromy, one big degree-one base
line supplies the actual positive-step extension in every even degree,
for any selection of boundary components, with no marking or growth input. -/
theorem positive_unipotent_curve_frames (hu : X.r.UnipotentBaseBoxes h a X.W)
    (hd : topologicalKrullDim P.O.X = 1) :
    ∃ A : X.W.T.X.Line, Big A ∧ BalancedPower h X.W 1 A ∧ ∀ k : ℕ,
      X.r.MarkedTop h X.W X.T.B (2*k) (((μ₁).hom.lineMap A) ^ (2*k)) ∧
      Prolongs D₁ ((P₁)^(2*k)) ((w₁)^(2*k)) (((μ₁).hom.lineMap A) ^ (2*k)) ∧
      ∀ m : ℕ, LowerFrames D₁ ((P₁)^(2*k)) ((w₁)^(2*k))
        ((Z₁).holLine cxPt (((μ₁).hom.lineMap A) ^ (2*k) * boundaryLine D₁ ^ m)) := by
  obtain ⟨A,hbig,hbal,hall⟩ := X.griffiths_unipotent_curve_frames h hu hd
  refine ⟨A,hbig,hbal,fun k ↦ ?_⟩
  have hm := (hall (2*k)).1
  have hp := (X.r.markedTop_iff_positive h X.W X.T.B k _).mp hm
  exact ⟨hm,hp,lowerFrames_boundary_pow X.T.B.active_snc hp⟩

end Positive.Active.SelectedFrame.SectionModel
end
