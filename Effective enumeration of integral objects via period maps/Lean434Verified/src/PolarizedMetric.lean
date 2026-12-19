import PolarizedDetection
import Mathlib.Analysis.Matrix.PosDef

/-!
# Polarized gradients on period charts and the logarithmic determinant

Pull back the degree minus one form along the column of the grading element.
Its image in the cotangent space can be calculated even at a critical point.
-/
noncomputable section
open Filter Topology Set Module
open scoped TensorProduct ComplexConjugate
open Q478.Hodge Q478.Hodge.HodgeGrading Q478.Hodge.PeriodTransport
open Positive.HodgeAdapter Positive.PeriodDifferential Positive.TransportAdapter
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
namespace Q478.Twelve.PolarizedMetric
open PeriodFrames PolarizedFrames CentralPolarization PolarizedDifferential PolarizedDetection

set_option maxHeartbeats 500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section Pullback
variable {T C : Type} [AddCommGroup T] [Module ℂ T] [AddCommGroup C] [Module ℂ C]
  {q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ} {J : HodgeGrading ℂ C} {a : T →ₗ[ℂ] C}

/-- The minus sign is the Hodge sign of degree minus one. -/
def gradient (q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ) (a : T →ₗ[ℂ] C) : T →ₗ⋆[ℂ] Dual ℂ T where
  toFun u := -(q (a u)).comp a
  map_add' u v := by
    apply LinearMap.ext
    intro w
    simp [map_add, add_comm]
  map_smul' c u := by
    apply LinearMap.ext
    intro w
    simp [map_smulₛₗ]

theorem gradient_apply (u v : T) : gradient q a u v = -q (a u) (a v) := rfl

variable (hq : Polarizes q J) (ha : ∀ u, a u ∈ J.piece (-1))
include hq in
theorem gradient_symm : (gradient q a).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  rw [gradient_apply, gradient_apply, map_neg, hq.symm.eq]

include hq ha

theorem gradient_pos_iff (u : T) : 0 < (gradient q a u u).re ↔ a u ≠ 0 := by
  rw [gradient_apply]
  constructor
  · rintro hp e
    simp [e] at hp
  · intro hn
    simpa [sg] using hq.pos (ha u) hn

theorem gradient_nonneg (u : T) : 0 ≤ (gradient q a u u).re := by
  by_cases h : a u = 0
  · simp [gradient_apply,h]
  · exact ((gradient_pos_iff hq ha u).mpr h).le

theorem gradient_ker : LinearMap.ker (gradient q a) = LinearMap.ker a := by
  ext u
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro e
    by_contra hn
    have hp := (gradient_pos_iff hq ha u).mpr hn
    simp [e] at hp
  · intro e
    apply LinearMap.ext
    intro v
    simp [gradient_apply,e]

theorem gradient_annihilator : (LinearMap.range (gradient q a)).dualCoannihilator =
    LinearMap.ker a := by
  ext u
  rw [Submodule.mem_dualCoannihilator, LinearMap.mem_ker]
  constructor
  · intro hu
    by_contra hn
    have hp := (gradient_pos_iff hq ha u).mpr hn
    rw [hu _ ⟨u,rfl⟩] at hp
    exact lt_irrefl _ hp
  · rintro hu _ ⟨v,rfl⟩
    simp [gradient_apply,hu]

/-- Every covector annihilating the null directions is a single metric row. -/
theorem gradient_range [FiniteDimensional ℂ T] : LinearMap.range (gradient q a) =
    (LinearMap.ker a).dualAnnihilator := by
  rw [← gradient_annihilator hq ha, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem gradient_bijective [FiniteDimensional ℂ T] (hi : Function.Injective a) :
    Function.Bijective (gradient q a) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, gradient_ker hq ha, LinearMap.ker_eq_bot]
    exact hi
  · rw [← LinearMap.range_eq_top, gradient_range hq ha, LinearMap.ker_eq_bot.mpr hi,
      Submodule.dualAnnihilator_bot]

end Pullback

section Volume
open scoped ComplexOrder
variable {T : Type} [AddCommGroup T] [Module ℂ T] {ι : Type} [Fintype ι]
  (m : T →ₗ⋆[ℂ] Dual ℂ T) (β : Basis ι ℂ T)

/-- The matrix of a sesquilinear form in a tangent frame. -/
def gram : Matrix ι ι ℂ := Matrix.of fun i j ↦ m (β i) (β j)

theorem gram_eval (c : ι → ℂ) : star c ⬝ᵥ (Matrix.mulVec (gram m β) c) =
    m (∑ i, c i • β i) (∑ j, c j • β j) := by
  simp only [dotProduct, Matrix.mulVec, gram, Matrix.of_apply, Pi.star_apply, map_sum,
    LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul,
    starRingEnd_apply]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

theorem gram_posDef (hs : m.IsSymm) (hp : ∀ u : T, u ≠ 0 → 0 < (m u u).re) :
    (gram m β).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    exact hs.eq (β j) (β i)
  · intro c hc
    rw [gram_eval]
    have hn : ∑ i, c i • β i ≠ 0 := fun e ↦ hc (funext
      ((Fintype.linearIndependent_iff.mp β.linearIndependent) c e))
    rw [Complex.pos_iff]
    refine ⟨hp _ hn,?_⟩
    have hreal := Complex.conj_eq_iff_re.mp (show conj (m (∑ i, c i • β i) (∑ i, c i • β i)) = _
      from hs.eq _ _)
    exact congrArg Complex.im hreal

end Volume

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
  {W G Y Z B : Type} [AddCommGroup W] [Module ℝ W] [Group G] [MulAction G Y]
  [DistribMulAction G W] [SMulCommClass G ℝ W] [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} (D : Datum b G Y M)
  {L : PeriodLocal.Model E G Y Z B} {S : Set E} (P : Patches L S)
  [CompleteSpace E] [CompleteSpace Z] [Countable G]
  (i x : S) (hx : x ∈ P.U i)

/-- The polarized Hermitian form on a tangent space, read on the complexified real stalk. -/
def metric : E →ₗ⋆[ℂ] Dual ℂ E :=
  gradient (stalkForm P b M i x hx) (stalkColumn D P i x hx)

theorem metric_symm : (metric D P i x hx).IsSymm := gradient_symm (stalk_polarizes D P i x hx)

theorem metric_nonneg (u : E) : 0 ≤ (metric D P i x hx u u).re :=
  gradient_nonneg (stalk_polarizes D P i x hx) (stalkColumn_mem D P i x hx) u

section HorizontalChart
variable (h : Horizontal (original D P i) x.val)
include h

theorem metric_trace (u v : E) : metric D P i x hx u v =
    -LinearMap.trace ℂ V ((adj M (lowering (flags D P i) x.val u)).comp
      (lowering (flags D P i) x.val v)) := by
  change -pair M (readFrame P b i x hx (stalkColumn D P i x hx u))
    (readFrame P b i x hx (stalkColumn D P i x hx v)) = _
  rw [read_column D P i x hx h,read_column D P i x hx h]
  rfl

theorem metric_pos_iff (u : E) : 0 < (metric D P i x hx u u).re ↔
    u ∉ invisible (original D P i) x.val := by
  rw [← stalkColumn_ker D P i x hx h, LinearMap.mem_ker]
  exact gradient_pos_iff (stalk_polarizes D P i x hx) (stalkColumn_mem D P i x hx) u

theorem metric_ker : LinearMap.ker (metric D P i x hx) = invisible (original D P i) x.val :=
  (gradient_ker (stalk_polarizes D P i x hx) (stalkColumn_mem D P i x hx)).trans
    (stalkColumn_ker D P i x hx h)

theorem metric_range [FiniteDimensional ℂ E] : LinearMap.range (metric D P i x hx) =
    (invisible (original D P i) x.val).dualAnnihilator := by
  rw [← stalkColumn_ker D P i x hx h]
  exact gradient_range (stalk_polarizes D P i x hx) (stalkColumn_mem D P i x hx)

end HorizontalChart

theorem metric_open_dense [FiniteDimensional ℂ E] {t : Set E} (ot : IsOpen t)
    (ht : t ⊆ Subtype.val '' P.U i) (hh : ∀ y ∈ t, Horizontal (original D P i) y)
    (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y) :
    ∃ good : Set E, IsOpen good ∧ good ⊆ t ∧ t ⊆ closure good ∧
      ∀ x : S, ∀ hx : x ∈ P.U i, x.val ∈ good → Function.Bijective (metric D P i x hx) ∧
        ∀ u : E, u ≠ 0 → 0 < (metric D P i x hx u u).re := by
  obtain ⟨good,ho,hs,hd,hg⟩ := stalk_open_dense D P i ot ht hh hi
  refine ⟨good,ho,hs,hd,fun y hy hgood ↦ ?_⟩
  have hj := (hg y hy hgood).1
  have hp := stalk_polarizes D P i y hy
  have hm := stalkColumn_mem D P i y hy
  refine ⟨gradient_bijective hp hm hj,fun u hu ↦ (gradient_pos_iff hp hm u).mpr ?_⟩
  exact fun h0 ↦ hu (hj (h0.trans (map_zero _).symm))

open scoped ComplexOrder in
theorem metric_det_pos {ι : Type} [Fintype ι] [DecidableEq ι] (β : Basis ι ℂ E)
    (h : Horizontal (original D P i) x.val) (hi : invisible (original D P i) x.val = ⊥) :
    0 < (gram (metric D P i x hx) β).det.re := by
  have hp : ∀ u : E, u ≠ 0 → 0 < (metric D P i x hx u u).re := by
    intro u hu
    rwa [metric_pos_iff D P i x hx h,hi,Submodule.mem_bot]
  exact (Complex.pos_iff.mp (gram_posDef _ β (metric_symm D P i x hx) hp).det_pos).1

section Columns
open AlgebraicGeometry OAI.NumberTheory.Transcendence Positive.Active.Higgs
variable {X : Scheme.{0}} [IsIntegral X] {A U F N : ModSh.{0,0,0} X.𝒪}
  {C : Type} [AddCommGroup C] [Module ℂ C]

/-- Compare one vector-valued differential with columns of a bundle map at a complex
point. Neither a basis of the cotangent space nor an inverse reading is part of this. -/
def Columns (a : E →ₗ[ℂ] C) (ψ : N.Hom A) (z : X.pt ℂ)
    (r : Fiber A z →ₗ[ℂ] Dual ℂ E) : Prop :=
  letI := z.evalOs.toAlgebra
  ∃ (m : ℕ) (e : Fin m → N z.support) (w : Fin m → C),
    ∀ v, a v = ∑ j, r (1 ⊗ₜ[X.Os z.support] ψ z.support (e j)) v • w j

variable {a : E →ₗ[ℂ] C} {ψ : N.Hom A} {z : X.pt ℂ} {r : Fiber A z →ₗ[ℂ] Dual ℂ E}

omit [IsIntegral X] in
/-- Evaluate a whole tensor, allowing arbitrarily many summands. -/
theorem ks_sum (θ : U.Hom (F.tensor A)) {H : ModSh.{0,0,0} X.𝒪}
    (ev : H.Pairing F X.𝒪.self) (y : X) (g : H y) (u : U y)
    {m : ℕ} (f : Fin m → F y) (α : Fin m → A y)
    (ht : θ y u = ∑ j, f j ⊗ₜ[X.𝒪 y] α j) :
    ks θ ev y (g ⊗ₜ[X.𝒪 y] u) = ∑ j, ev y g (f j) • α j := by
  unfold ks
  simp only [ModSh.Hom.comp_stalk, LinearMap.comp_apply]
  rw [ModSh.Hom.tensor_tmul,ht,TensorProduct.tmul_sum,map_sum,map_sum,map_sum]
  rfl

omit [CompleteSpace E] in
/-- At the comparison point it suffices to identify the tensor of a single
algebraic Higgs column, in dual local coordinates on the next piece. -/
theorem columns_of_tensor {H : ModSh.{0,0,0} X.𝒪} (θ : U.Hom (F.tensor A))
    (ev : H.Pairing F X.𝒪.self) (u : U z.support) {m : ℕ}
    (f : Fin m → F z.support) (g : Fin m → H z.support) (α : Fin m → A z.support)
    (w : Fin m → C) (ht : θ z.support u = ∑ j, f j ⊗ₜ[X.𝒪 z.support] α j)
    (hg : ∀ j k, ev z.support (g j) (f k) = if j = k then 1 else 0)
    (ha : letI := z.evalOs.toAlgebra
          ∀ v, a v = ∑ j, r (1 ⊗ₜ[X.Os z.support] α j) v • w j) :
    Columns a (ks θ ev) z r := by
  let := z.evalOs.toAlgebra
  have he (j) : ks θ ev z.support (g j ⊗ₜ[X.𝒪 z.support] u) = α j := by
    rw [ks_sum θ ev _ _ _ f α ht]
    simp [hg, ite_smul]
  refine ⟨m,fun j ↦ g j ⊗ₜ[X.𝒪 z.support] u,w,fun v ↦ ?_⟩
  simp only [he]
  exact ha v

omit [CompleteSpace E] [IsIntegral X] in
/-- Pairing with the polarized column gives actual linear combinations of the
algebraic rows, including at a point where the derivative drops rank. -/
theorem Columns.gradient_mem (h : Columns a ψ z r) (q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ) (u : E) :
    letI := z.evalOs.toAlgebra
    gradient q a u ∈ Submodule.span ℂ (Set.range fun d : N z.support ↦
      r (1 ⊗ₜ[X.Os z.support] ψ z.support d)) := by
  let := z.evalOs.toAlgebra
  obtain ⟨m,e,w,he⟩ := h
  have hrow : gradient q a u = ∑ j, (-q (a u) (w j)) • r (1 ⊗ₜ[X.Os z.support] ψ z.support (e j)) := by
    apply LinearMap.ext
    intro v
    rw [gradient_apply, he v]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      neg_mul, Finset.sum_neg_distrib, mul_comm]
  rw [hrow]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e j,rfl⟩)

variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
/-- Cotangent generation by polarized rows gives surjectivity at the actual
local ring by reduction to the complex fibre. -/
theorem Columns.surjective (h : Columns a ψ z r) {q : C →ₗ⋆[ℂ] C →ₗ[ℂ] ℂ}
    (hg : Function.Surjective (gradient q a)) {n : ℕ} (hA : A.VBOfRank n)
    (hn : n ≤ finrank ℂ E) : Function.Surjective (ψ z.support) := by
  let := z.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (X.Os z.support) ℂ) := inferInstanceAs (IsLocalHom z.evalOs)
  obtain ⟨bA⟩ := hA.exists_os_basis z.support
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.span_eq (LinearMap.range (ψ z.support))]
  apply stalk_span bA hn (ψ z.support) r
  apply top_unique
  intro φ _
  obtain ⟨u,rfl⟩ := hg φ
  exact h.gradient_mem q u

/-- It suffices to have the comparison on a dense set in a single chart.
No analytic inverse on the cotangent fibre is required. -/
def Compared (t : Set E) (ψ : N.Hom A) : Prop :=
  t ⊆ closure {y | y ∈ t ∧ ∃ (x : S) (hx : x ∈ P.U i), x.val = y ∧
    ∃ (z : X.pt ℂ) (r : Fiber A z →ₗ[ℂ] Dual ℂ E), Columns (stalkColumn D P i x hx) ψ z r}

variable {t : Set E} (ot : IsOpen t) (nt : t.Nonempty) (ht : t ⊆ Subtype.val '' P.U i)
  (hh : ∀ y ∈ t, Horizontal (original D P i) y)
  (hi : ∀ y ∈ t, ∀ᶠ z in 𝓝 y, D.flag (P.F i z) = D.flag (P.F i y) → z = y)
  {n : ℕ} (hn : n ≤ finrank ℂ E)

include ot nt ht hh hi hn

theorem exists_surjective (hA : A.VBOfRank n) (hc : Compared D P i t ψ) :
    ∃ z : X.pt ℂ, Function.Surjective (ψ z.support) := by
  obtain ⟨good,ho,hs,hd,hg⟩ := metric_open_dense D P i ot ht hh hi
  obtain ⟨y,hy⟩ := nt
  obtain ⟨y',hy'⟩ := (mem_closure_iff_frequently.mp (hd hy)).exists
  obtain ⟨w,⟨_,x,hx,he,z,r,hc'⟩,hw⟩ := ((mem_closure_iff_frequently.mp (hc (hs hy'))).and_eventually
    (ho.eventually_mem hy')).exists
  have hbij := (hg x hx (he.symm ▸ hw)).1
  exact ⟨z,hc'.surjective (q := stalkForm P b M i x hx) hbij.2 hA hn⟩

open CategoryTheory OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive.Active
variable {π : X ⟶ Sp ℂ} {Δ : Set X} (hΔ : SNCN π Δ n)
include hΔ

/-- For a full-dimensional bundle of selected logarithmic forms the sole
positivity input is bigness of its determinant. -/
theorem big_log_of_columns {φ : N.Hom (logCotangent π Δ)} (hN : N.VBOfRank n)
    (hc : Compared D P i t φ) (hb : Big N.detLine) : Big (logCanonical π Δ) := by
  obtain ⟨z,hs⟩ := exists_surjective D P i ot nt ht hh hi hn hΔ.logCot hc
  obtain ⟨bN⟩ := hN.exists_basis z.support
  obtain ⟨bA⟩ := hΔ.logCot.exists_basis z.support
  let := Module.Finite.of_basis bA
  let e := bN.equiv bA (Equiv.refl _)
  have hinj := OrzechProperty.injective_of_surjective_of_injective e.toLinearMap
    (φ z.support) e.injective hs
  exact Positive.LogDifferential.big_logCanonical_of_injective hΔ hN φ hinj hb

/-- With excess rank one retains the genuine contraction kernel. There is no
separate infinitesimal Torelli hypothesis on the algebraic grading. -/
theorem big_log_of_grading (K : Grading (logCotangent π Δ) N)
    (hc : Compared D P i t K.contraction) (hk : KernelBound K.contraction.ker.mod (K.rank - n))
    (hw : Big K.weight) : Big (logCanonical π Δ) := by
  obtain ⟨z,hs⟩ := exists_surjective D P i ot nt ht hh hi hn hΔ.logCot hc
  have ha := K.determinant (H := K.weight) (l := 1) hΔ
    (K.separates_of_stalk hΔ.logCot hs) hk
    (by simpa using (approximable_of_qEff (X := X) qEff_one))
  simpa only [pow_one, mul_div_cancel] using ha.big_mul_pow hw 1

end Columns

end Q478.Twelve.PolarizedMetric
