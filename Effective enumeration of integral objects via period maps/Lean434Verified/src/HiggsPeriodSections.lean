import HiggsLogBig
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Determinant sections realizing a period flag on a single model

We use actual exterior coordinates and the product linear system of the
filtration steps. The rows come from algebraic line-to-bundle morphisms by
reduction to the residue field. Local bases can vary from point to point.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter LogPullback
namespace Higgs
namespace Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {n m : ℕ}

/-- A frame has a nonzero exterior product, including in degree zero. -/
theorem wedge_ne_zero {v : Fin n → V} (hv : LinearIndependent ℂ v) :
    exteriorPower.ιMulti ℂ n v ≠ 0 := by
  have h := (exteriorPower.ιMulti_family_linearIndependent_field n hv).ne_zero
    (Set.powersetCard.ofFinEmbEquiv (OrderEmbedding.ofStrictMono id strictMono_id))
  rw [exteriorPower.ιMulti_family, Equiv.symm_apply_apply] at h
  exact h

/-- Recover the subspace from the annihilator under exterior multiplication. -/
theorem mem_span_iff {v : Fin n → V} (hv : LinearIndependent ℂ v) (x : V) :
    x ∈ Submodule.span ℂ (Set.range v) ↔
      ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ιMulti ℂ n v = 0 := by
  have hh : ExteriorAlgebra.ιMulti ℂ (n+1) (Fin.cons x v) =
      ExteriorAlgebra.ι ℂ x * ExteriorAlgebra.ιMulti ℂ n v := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero]
    simp [Matrix.vecTail]
  rw [← hh]
  constructor
  · intro hx
    exact (ExteriorAlgebra.ιMulti ℂ (n+1)).map_linearDependent _
      (fun hi => (linearIndependent_finCons.mp hi).2 hx)
  · intro hx
    by_contra h
    exact wedge_ne_zero (hv.finCons h) (Subtype.ext hx)

/-- Proportional nonzero exterior vectors have the same span. -/
theorem span_eq_of_wedge {v w : Fin n → V} {c : ℂ} (hc : c ≠ 0)
    (hv : exteriorPower.ιMulti ℂ n v ≠ 0)
    (he : exteriorPower.ιMulti ℂ n v = c • exteriorPower.ιMulti ℂ n w) :
    Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w) := by
  have hw : exteriorPower.ιMulti ℂ n w ≠ 0 := fun h => hv (by rw [he,h,smul_zero])
  have iv : LinearIndependent ℂ v := by
    by_contra h
    exact hv ((exteriorPower.ιMulti ℂ n).map_linearDependent _ h)
  have iw : LinearIndependent ℂ w := by
    by_contra h
    exact hw ((exteriorPower.ιMulti ℂ n).map_linearDependent _ h)
  have eq : ExteriorAlgebra.ιMulti ℂ n v = c • ExteriorAlgebra.ιMulti ℂ n w :=
    congrArg Subtype.val he
  ext x
  rw [mem_span_iff iv, mem_span_iff iw, eq, mul_smul_comm, smul_eq_zero, or_iff_right hc]

/-- Rows in a fixed marking. We allow all ordered minors to avoid choosing
an ordering on a set of columns when applying this to Higgs maps. -/
def minor (b : Basis (Fin m) ℂ V) (v : Fin n → V) (j : Fin n → Fin m) : ℂ :=
  (Matrix.of fun i k => b.coord (j k) (v i)).det

theorem coord (b : Basis (Fin m) ℂ V) (v : Fin n → V) (s : Set.powersetCard (Fin m) n) :
    (b.exteriorPower n).repr (exteriorPower.ιMulti ℂ n v) s =
      minor b v (Set.powersetCard.ofFinEmbEquiv.symm s) := by
  rw [exteriorPower.basis_repr_apply,exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

theorem exists_minor (b : Basis (Fin m) ℂ V) {v : Fin n → V} (hv : LinearIndependent ℂ v) :
    ∃ j, minor b v j ≠ 0 := by
  by_contra! h
  apply wedge_ne_zero hv
  apply (b.exteriorPower n).repr.injective
  ext s
  rw [coord,h,map_zero,Finsupp.zero_apply]

theorem span_eq_of_minors {b : Basis (Fin m) ℂ V} {v w : Fin n → V} {c : ℂ}
    (hc : c ≠ 0) {j : Fin n → Fin m} (hj : minor b v j ≠ 0)
    (h : ∀ l, minor b v l = c * minor b w l) :
    Submodule.span ℂ (Set.range v) = Submodule.span ℂ (Set.range w) := by
  apply span_eq_of_wedge hc
  · intro h0
    apply hj
    have e := exteriorPower.pairingDual_ιMulti_ιMulti (b.coord ∘ j) v
    rw [h0,map_zero] at e
    exact e.symm
  · apply (b.exteriorPower n).repr.injective
    ext s
    rw [coord, map_smul, Finsupp.smul_apply, coord, smul_eq_mul,h]

/-- One nonvanishing coordinate suffices to detect independence. -/
theorem independent_of_minor {b : Basis (Fin m) ℂ V} {v : Fin n → V}
    {j : Fin n → Fin m} (hj : minor b v j ≠ 0) : LinearIndependent ℂ v := by
  by_contra h
  have e := exteriorPower.pairingDual_ιMulti_ιMulti (b.coord ∘ j) v
  rw [(exteriorPower.ιMulti ℂ n).map_linearDependent _ h,map_zero] at e
  exact hj e.symm

section Bundles
variable {Z : Scheme.{0}}

/-- A twisted family of columns of a rank `n` vector bundle. Neither
pointwise generation nor any analytic comparison is part of these data. -/
structure Block (Z : Scheme.{0}) (n m : ℕ) where
  N : ModSh.{0,0,0} Z.𝒪
  rank : N.VBOfRank n
  L : Z.Line
  col : Fin m → L.toMod.Hom N

namespace Block
variable (A : Block Z n m)

def line : Z.Line := A.N.detLine / A.L ^ n

def detSection (j : Fin n → Fin m) : Z.Raw :=
  fun y => A.rank.volume y (fun i => ModSh.lineCoeff (A.col (j i)) y)

theorem reg (j : Fin n → Fin m) : A.line.Reg (A.detSection j) := by
  have h := LogDifferential.reg_wedge A.rank (L := fun _ => A.L) (fun i => A.col (j i))
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Generation is only checked at the centre, before taking determinants. -/
def Generates (y : Z) : Prop :=
  Submodule.span (Z.Os y) (Set.range (fun k => ModSh.lineCoeff (A.col k) y)) = ⊤

theorem exists_ne {x : Z.pt ℂ} (hg : A.Generates x.support) :
    ∃ j, x.eval (A.detSection j) ≠ 0 := by
  let y := x.support
  obtain ⟨b⟩ := A.rank.exists_os_basis y
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis b
  let := Module.finitePresentation_of_projective (Z.Os y) (A.N y)
  let v := fun k => ModSh.lineCoeff (A.col k) y
  have hv : Submodule.span (Z.Os y) (Set.range v) = ⊤ := hg
  obtain ⟨ι,t,c,hc⟩ := Module.exists_basis_of_span_of_flat _ hv
  let e := b.indexEquiv c
  have he : ⇑(c.reindex e.symm) = (fun i => ModSh.lineCoeff (A.col (t (e i))) y) := by
    funext i
    simpa only [Basis.reindex_apply, Equiv.symm_symm, v] using hc (e i)
  refine ⟨t ∘ e, ?_⟩
  have hu := A.rank.isUnit_volume_basis (c.reindex e.symm)
  rw [he] at hu
  exact isUnit_iff_ne_zero.mp (hu.map x.evalOs)

/-- A row of the column matrix, in the fixed marking, reduced modulo the
maximal ideal. The stalk basis need not be coherent as the point varies. -/
def rows (b : Basis (Fin m) ℂ V) (x : Z.pt ℂ)
    (e : Basis (Fin n) (Z.Os x.support) (A.N x.support)) (i : Fin n) : V :=
  b.equivFun.symm (fun k => x.evalOs (e.repr (ModSh.lineCoeff (A.col k) x.support) i))

/-- The scalar is a unit and is independent of the chosen minor. -/
theorem eval_det (b : Basis (Fin m) ℂ V) (x : Z.pt ℂ)
    (e : Basis (Fin n) (Z.Os x.support) (A.N x.support)) :
    ∃ u : ℂ, u ≠ 0 ∧ ∀ j, x.eval (A.detSection j) = u * minor b (A.rows b x e) j := by
  refine ⟨_,isUnit_iff_ne_zero.mp ((A.rank.isUnit_volume_basis e).map x.evalOs),?_⟩
  intro j
  rw [Scheme.pt.eval_def,detSection,A.rank.volume_basis e,map_mul,Basis.det_apply,RingHom.map_det]
  congr 1
  unfold minor
  apply congrArg Matrix.det
  ext i k
  rw [Matrix.of_apply,rows,b.coord_equivFun_symm]
  rfl

/-- Only inclusion in the prescribed subspace, not equality, is requested. -/
def LiesIn (b : Basis (Fin m) ℂ V) (x : Z.pt ℂ) (W : Submodule ℂ V) : Prop :=
  ∃ e : Basis (Fin n) (Z.Os x.support) (A.N x.support), ∀ i, A.rows b x e i ∈ W

/-- If the maximal minors do not all vanish then these rows fill any
containing subspace of dimension at most `n`. -/
theorem span_rows [FiniteDimensional ℂ V] {b : Basis (Fin m) ℂ V} {x : Z.pt ℂ}
    {e : Basis (Fin n) (Z.Os x.support) (A.N x.support)} {W : Submodule ℂ V}
    (hr : ∀ i, A.rows b x e i ∈ W) (hd : finrank ℂ W ≤ n)
    {j} (hj : minor b (A.rows b x e) j ≠ 0) :
    Submodule.span ℂ (Set.range (A.rows b x e)) = W := by
  apply Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.range_subset_iff.mpr hr))
  rw [finrank_span_eq_card (independent_of_minor hj), Fintype.card_fin]
  exact hd

theorem eq_of_projective [FiniteDimensional ℂ V] {b : Basis (Fin m) ℂ V}
    {x y : Z.pt ℂ} {W U : Submodule ℂ V} (hx : A.LiesIn b x W) (hy : A.LiesIn b y U)
    (hw : finrank ℂ W ≤ n) (hu : finrank ℂ U ≤ n)
    {j} (hn : x.eval (A.detSection j) ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hp : ∀ l, x.eval (A.detSection l) = c * y.eval (A.detSection l)) : W = U := by
  obtain ⟨e,he⟩ := hx
  obtain ⟨f,hf⟩ := hy
  obtain ⟨u,hu',eu⟩ := A.eval_det b x e
  obtain ⟨v,hv,ev⟩ := A.eval_det b y f
  have hn' : minor b (A.rows b x e) j ≠ 0 := fun h => hn (by rw [eu,h,mul_zero])
  have hm (l) : minor b (A.rows b x e) l = (c * v / u) * minor b (A.rows b y f) l := by
    have h := hp l
    rw [eu,ev] at h
    rw [div_mul_eq_mul_div,eq_div_iff hu',mul_comm, h, mul_assoc]
  have hy' : minor b (A.rows b y f) j ≠ 0 := fun h => hn' (by rw [hm,h,mul_zero])
  rw [← A.span_rows he hw hn', ← A.span_rows hf hu hy']
  exact span_eq_of_minors (div_ne_zero (mul_ne_zero hc hv) hu') hn' hm

end Block
end Bundles

section Segre
variable {ι : Type} [Fintype ι] {κ : ι → Type}

/-- A single nonzero Segre coordinate gives proportionality separately
in every block. No choice of compatible row normalizations is needed. -/
theorem projective_factor (f g : ∀ p, κ p → ℂ) (a : ∀ p, κ p)
    (hn : ∏ p, f p (a p) ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ j : ∀ p, κ p, ∏ p, f p (j p) = c * ∏ p, g p (j p)) (p : ι) :
    f p (a p) ≠ 0 ∧ ∃ d : ℂ, d ≠ 0 ∧ ∀ l, f p l = d * g p l := by
  classical
  have hn' : ∏ p, g p (a p) ≠ 0 := fun e => hn (by rw [h a,e,mul_zero])
  let t := Finset.univ.erase p
  let u := ∏ i ∈ t, f i (a i)
  let v := ∏ i ∈ t, g i (a i)
  have h1 := Finset.prod_ne_zero_iff.mp hn
  have h2 := Finset.prod_ne_zero_iff.mp hn'
  have hu : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h1 i (Finset.mem_univ i)
  have hv : v ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => h2 i (Finset.mem_univ i)
  refine ⟨h1 p (Finset.mem_univ p), c * v / u, div_ne_zero (mul_ne_zero hc hv) hu, ?_⟩
  intro l
  have replace (r : ∀ i, κ i → ℂ) :
      (∏ i, r i (Function.update a p l i)) = r p l * ∏ i ∈ t, r i (a i) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have e := h (Function.update a p l)
  rw [replace f,replace g] at e
  rw [div_mul_eq_mul_div,eq_div_iff hu]
  exact e.trans (by change c * (g p l * v) = c * v * g p l; rw [mul_assoc,mul_comm (g p l)])

end Segre

section Flags
variable [FiniteDimensional ℂ V] {M : Model V} {B Q R : Flag M} {Z : Scheme.{0}}

/-- Constancy of all filtration ranks in a single graph neighbourhood. -/
theorem rank_hood (h : Q ∈ B.hood) (p : ℤ) :
    finrank ℂ (Q.fil p) = finrank ℂ (B.fil p) := by
  have le (A C : Flag M) (h : dist (A.P p) (C.P p) < 1) :
      finrank ℂ (A.fil p) ≤ finrank ℂ (C.fil p) := by
    let L : A.fil p →ₗ[ℂ] C.fil p :=
      (((C.P p).toLinearMap.domRestrict _).codRestrict _ fun _ => C.P_mem _ _)
    exact L.finrank_le_finrank_of_injective (fun u v e => Subtype.ext
      (Flag.injOn_P h u.2 v.2 (congrArg Subtype.val e)))
  exact le_antisymm (le Q B (Flag.hood_close h p))
    (le B Q (by rw [dist_comm]; exact Flag.hood_close h p))

/-- Only strict rank drops to positive rank are recorded. A top step, a
zero step and any number of repeated steps require no bundle at all. -/
def jumps (B : Flag M) : Finset ℤ :=
  M.steps.filter fun p => 0 < finrank ℂ (B.fil p) ∧ finrank ℂ (B.fil p) < finrank ℂ (B.fil (p-1))

theorem ext_jumps (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    (h : ∀ p ∈ jumps B, Q.fil p = R.fil p) : Q = R := by
  apply Flag.ext_steps
  intro i hi
  obtain ⟨hl,hh⟩ := Finset.mem_Icc.mp hi
  clear hi
  induction i, hl using Int.leInduction with
  | base => rw [Q.pos.top,R.pos.top]
  | succ i hli ih =>
    by_cases hz : 0 < finrank ℂ (B.fil (i+1))
    · by_cases hd : finrank ℂ (B.fil (i+1)) < finrank ℂ (B.fil i)
      · exact h _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hh⟩,hz,by rw [add_sub_cancel_right]; exact hd⟩)
      · have he (A : Flag M) (ha : A ∈ B.hood) : A.fil (i+1) = A.fil i := by
          apply Submodule.eq_of_le_of_finrank_le (A.pos.anti (by omega))
          rw [rank_hood ha,rank_hood ha]
          exact le_of_not_gt hd
        rw [he Q hq,he R hr,ih (by omega)]
    · have he (A : Flag M) (ha : A ∈ B.hood) : A.fil (i+1) = ⊥ := by
        rw [← Submodule.finrank_eq_zero,rank_hood ha]
        exact Nat.eq_zero_of_not_pos hz
      rw [he Q hq, he R hr]

/-- Geometric input: one twisted column map per proper filtration jump.
The ranks are determined by the flag at the centre, not supplied separately. -/
structure System (Z : Scheme.{0}) (B : Flag M) (m : ℕ) where
  block : ∀ p : ↥(jumps B), Block Z (finrank ℂ (B.fil p.val)) m

namespace System
variable (D : System Z B m)

abbrev Index (B : Flag M) (m : ℕ) := ∀ p : ↥(jumps B), Fin (finrank ℂ (B.fil p.val)) → Fin m

def line : Z.Line := ∏ p, (D.block p).line

def sectionAt (a : Index B m) : Z.Raw := ∏ p, (D.block p).detSection (a p)

omit [FiniteDimensional ℂ V] in
theorem reg (a : Index B m) : D.line.Reg (D.sectionAt a) :=
  LineBundle.reg_prod (N := fun p => (D.block p).line)
    (f := fun p => (D.block p).detSection (a p)) fun p _ => (D.block p).reg _

omit [FiniteDimensional ℂ V] in
theorem exists_ne {x : Z.pt ℂ} (hg : ∀ p, (D.block p).Generates x.support) :
    ∃ a, x.eval (D.sectionAt a) ≠ 0 := by
  choose a ha using fun p => (D.block p).exists_ne (x := x) (hg p)
  refine ⟨a,?_⟩
  rw [sectionAt,map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => ha p

/-- The projectivized product of the constructed sections recovers the
actual flag wherever it is defined. No differentiability of row choices. -/
theorem flag_eq {b : Basis (Fin m) ℂ V} {x y : Z.pt ℂ} (hq : Q ∈ B.hood) (hr : R ∈ B.hood)
    (hx : ∀ p, (D.block p).LiesIn b x (Q.fil p.val))
    (hy : ∀ p, (D.block p).LiesIn b y (R.fil p.val))
    {a} (hn : x.eval (D.sectionAt a) ≠ 0) {c : ℂ} (hc : c ≠ 0)
    (hp : ∀ j, x.eval (D.sectionAt j) = c * y.eval (D.sectionAt j)) : Q = R := by
  apply ext_jumps hq hr
  intro i hi
  let p : ↥(jumps B) := ⟨i,hi⟩
  simp only [sectionAt,map_prod] at hn hp
  obtain ⟨hne,d,hd,he⟩ := projective_factor (κ := fun p : ↥(jumps B) =>
    Fin (finrank ℂ (B.fil p.val)) → Fin m) (fun p j => x.eval ((D.block p).detSection j))
    (fun p j => y.eval ((D.block p).detSection j)) a hn hc hp p
  exact (D.block p).eq_of_projective (hx p) (hy p) (rank_hood hq i).le (rank_hood hr i).le hne hd he

end System
end Flags

end Plucker

section ChartSections
open Plucker
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}
  {n m r : ℕ} {Z : Scheme.{0}} {B : Flag M} {F : Cn r → Flag M}
  {v : Cn r → Z.pt ℂ} {W : Set (Cn r)}

/-- Nonzero fibres of the projectivized products have just one flag value. -/
theorem Plucker.System.projectiveFlags (D : System Z B m) (b : Basis (Fin m) ℂ V)
    (hh : ∀ y ∈ W, F y ∈ B.hood)
    (hr : ∀ y ∈ W, ∀ p, (D.block p).LiesIn b (v y) ((F y).fil p.val)) :
    ProjectiveFlags F (fun y a => (v y).eval (D.sectionAt a)) W := by
  rintro x hx ⟨a,ha⟩
  refine ⟨Set.univ,univ_mem,(Set.countable_singleton (F x)).mono ?_⟩
  rintro _ ⟨y,⟨⟨hy,_⟩,c,hc,he⟩,rfl⟩
  exact D.flag_eq (hh y hy) (hh x hx) (hr y hy) (hr x hx)
    (a := a) (fun h => mul_ne_zero hc ha ((he a).symm.trans h)) hc he

/-- A single rectangular family suffices when there is at most one proper
flag step. Its rank only needs to bound the rank of the step from above. -/
theorem Plucker.Block.projectiveFlags_of_single_jump (D : Block Z n m) (b : Basis (Fin m) ℂ V)
    {p : ℤ} (hj : ∀ i ∈ jumps B, i = p) (hd : finrank ℂ (B.fil p) ≤ n)
    (hh : ∀ y ∈ W, F y ∈ B.hood) (hr : ∀ y ∈ W, D.LiesIn b (v y) ((F y).fil p)) :
    ProjectiveFlags F (fun y j => (v y).eval (D.detSection j)) W := by
  rintro x hx ⟨a,ha⟩
  refine ⟨Set.univ,univ_mem,(Set.countable_singleton (F x)).mono ?_⟩
  rintro _ ⟨y,⟨⟨hy,_⟩,c,hc,he⟩,rfl⟩
  change F y = F x
  apply ext_jumps (hh y hy) (hh x hx)
  intro i hi
  rw [hj i hi]
  exact D.eq_of_projective (hr y hy) (hr x hx) ((rank_hood (hh y hy) p).le.trans hd)
    ((rank_hood (hh x hx) p).le.trans hd) (j := a) (fun h => mul_ne_zero hc ha ((he a).symm.trans h)) hc he

variable {T : SchFT ℂ} {c : Analytic.Chart X (Cn (dim T.X))}
  {u : Cn (dim T.X) → T.ratPt} {z : Cn (dim T.X)} {liesOver : X → T.X.pt ℂ → Prop}

/-- Construct the actual flag ratios from a germ, not a prescribed domain,
nonzero minor, system of analytic coordinates, or fibre-countability test. -/
theorem Plucker.System.flagRatios (D : System T.X (q (c.symm z)) m) (b : Basis (Fin m) ℂ V)
    (hh : ChartHorizontal A q) (hc : ∀ᶠ y in 𝓝 z, y ∈ c.target ∩ c.symm ⁻¹' A)
    (hu : ∀ᶠ y in 𝓝 z, HolAt u y ∧ liesOver (c.symm y) (u y).val)
    (hg : ∀ p, (D.block p).Generates (u z).val.support)
    (hr : ∀ᶠ y in 𝓝 z, ∀ p, (D.block p).LiesIn b (u y).val ((q (c.symm y)).fil p.val)) :
    FlagRatios A q T D.line liesOver := by
  have hq : ContinuousAt (q ∘ c.symm) z :=
    Horizontal.continuousAt (hh c z hc.self_of_nhds.1 hc.self_of_nhds.2)
  have hhood := hq.eventually (q (c.symm z)).hood_mem_nhds
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp ((hc.and hu).and (hhood.and hr))
  obtain ⟨a,ha⟩ := D.exists_ne (x := (u z).val) hg
  have ht (j) : (D.line ^ 1).Reg (D.sectionAt j) := by rw [pow_one]; exact D.reg j
  exact FlagRatios.of_sections (u := u) (c := c) (i := a) Nat.one_pos ht ho
    (fun _ h => (hU h).1.1) (fun _ h => (hU h).1.2) hz ha
    (D.projectiveFlags b (fun _ h => (hU h).2.1) (fun _ h => (hU h).2.2))

variable [IsIntegral T.X] {E : ModSh.{0,0,0} T.X.𝒪} {D : Set T.X} {H : T.X.Line}
    {C : Grading (logCotangent T.π D) E} {a : Fin m → H.toMod.Hom C.source}

/-- Use the actual contraction. The determinant sections of this block are
by definition the maximal minors `Grading.minor` of `HiggsLogBig`. -/
def Grading.pluckerBlock (C : Grading (logCotangent T.π D) E) (hD : SNC T.π D)
    (a : Fin m → H.toMod.Hom C.source) : Block T.X (dim T.X) m where
  N := logCotangent T.π D
  rank := (sncn_of_dim hD).logCot
  L := H
  col i := C.contraction.comp (a i)

/-- Single-step case: recover the period flag from the Higgs minors themselves.
The chart can be shrunk at the centre. No generation hypothesis, projective
fibre test or map from an auxiliary big line to the log canonical is needed. -/
theorem big_log_of_plucker_gauss [IsProjective T.π] (hD : SNC T.π D)
    (hh : ChartHorizontal A q) (hi : ChartImmersion A q)
    (hc : ∀ᶠ y in 𝓝 z, y ∈ c.target ∩ c.symm ⁻¹' A) (hu : ∀ᶠ y in 𝓝 z, HolAt u y)
    (b : Basis (Fin m) ℂ V) {p : ℤ} (hj : ∀ i ∈ jumps (q (c.symm z)), i = p)
    (hd : finrank ℂ ((q (c.symm z)).fil p) ≤ dim T.X)
    (hr : ∀ᶠ y in 𝓝 z, (C.pluckerBlock hD a).LiesIn b (u y).val ((q (c.symm y)).fil p))
    (hf : ∀ᶠ y in 𝓝 z, ∃ (e : Basis (Fin (dim T.X)) (T.X.Os (u y).val.support)
        (logCotangent T.π D (u y).val.support)) (R : Fin m → V →ₗ[ℂ] V),
      GraphFormula (q ∘ c.symm) y (u y).val C.contraction e
        (fun i => ModSh.lineCoeff (a i) (u y).val.support) R)
    (hH : QEff H) : Big (logCanonical T.π D) := by
  have hq : ContinuousAt (q ∘ c.symm) z :=
    Horizontal.continuousAt (hh c z hc.self_of_nhds.1 hc.self_of_nhds.2)
  have hhood := hq.eventually (q (c.symm z)).hood_mem_nhds
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp ((hc.and hu).and (hf.and (hhood.and hr)))
  apply big_log_of_gauss (C := C) (a := a) (u := u) (c := c) hD hh hi ho ⟨z,hz⟩
    (fun _ h => (hU h).1.1) (fun _ h => (hU h).1.2) (fun _ h => (hU h).2.1) _ hH
  exact (C.pluckerBlock hD a).projectiveFlags_of_single_jump (F := q ∘ c.symm)
    (v := fun y => (u y).val) b hj hd (fun _ h => (hU h).2.2.1) (fun _ h => (hU h).2.2.2)

end ChartSections

end Higgs

namespace SelectedFrame

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} (F : SelectedFrame G H L f P)
variable {T : SchFT ℂ}
    {j : P.O ⟶ T}

open Higgs.Plucker
variable {m : ℕ} {i : J.obj.ratPt} {x : P.T.ratPt} {B : Flag M}

/-- A chart of the chosen frame contains a representative at every point of
its image. It is not necessary to descend a single-valued flag globally. -/
theorem periodTest_of_plucker_sections (D : System T.X B m) (b : Basis (Fin m) ℂ V)
    {U : Set P.T.ratPt} (ha : ∀ y ∈ U, F.B.obj y ∈ F.A i)
    (hh : ∀ y ∈ U, F.q i (F.B.obj y) ∈ B.hood)
    (hr : ∀ y ∈ U, ∀ p, (D.block p).LiesIn b (j.pt (F.B.base y)).val
      ((F.q i (F.B.obj y)).fil p.val)) :
    F.PeriodTest (F.B.base '' U) (fun z a => (j.pt z).val.eval (D.sectionAt a)) := by
  intro A hs _ hn hp
  apply Set.Subsingleton.countable
  rintro _ ⟨w,hw,rfl⟩ _ ⟨z,hz,rfl⟩
  obtain ⟨y,hy,rfl⟩ := hs hw
  obtain ⟨v,hv,rfl⟩ := hs hz
  obtain ⟨a,ha'⟩ := hn _ hw
  obtain ⟨c,hc,he⟩ := hp _ hw _ hz
  rw [← F.lift i y (ha _ hy),← F.lift i v (ha _ hv)]
  exact congrArg (Quotient.mk _) (D.flag_eq (hh _ hy) (hh _ hv) (hr _ hy) (hr _ hv) ha' hc he)

/-- From the actual holomorphic lift one gets a period test on an open
neighbourhood of the centre. Only the row inclusions are needed as germs. -/
theorem eventually_periodTest_of_plucker (hi : F.B.obj x ∈ F.A i)
    (D : System T.X (F.q i (F.B.obj x)) m) (b : Basis (Fin m) ℂ V)
    (hr : ∀ᶠ y in 𝓝 x, ∀ p, (D.block p).LiesIn b (j.pt (F.B.base y)).val
      ((F.q i (F.B.obj y)).fil p.val)) :
    ∃ W : Set P.O.ratPt, IsOpen W ∧ F.B.base x ∈ W ∧
      F.PeriodTest W (fun z a => (j.pt z).val.eval (D.sectionAt a)) := by
  have hc : ContinuousAt (F.q i) (F.B.obj x) := by
    rw [F.eq]
    exact (((L (f.pt i)).hol_extend (F.sub i hi)).comp (f.regAt_pt _)).continuousAt
  have h₁ := F.B.cont.continuousAt.eventually ((F.opened i).eventually_mem hi)
  have h₂ := (hc.comp F.B.cont.continuousAt).eventually (F.q i (F.B.obj x)).hood_mem_nhds
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (hr.and (h₁.and h₂))
  refine ⟨F.B.base '' U,F.B.etale.isOpenMap U ho,⟨x,hx,rfl⟩,?_⟩
  exact F.periodTest_of_plucker_sections (j := j) (i := i) D b (fun _ h => (hu h).2.1)
    (fun _ h => (hu h).2.2) (fun _ h => (hu h).1)

variable [Smooth T.π] [IsIntegral T.X] [IsProjective T.π] [IsOpenImmersion j.hom]

/-- Bigness of the product of the twisted determinants. Generation is
needed only at one stalk. No nonzero section or period test is an input. -/
theorem big_of_plucker (hi : F.B.obj x ∈ F.A i)
    (D : System T.X (F.q i (F.B.obj x)) m) (b : Basis (Fin m) ℂ V)
    (hg : ∀ p, (D.block p).Generates (j.pt (F.B.base x)).val.support)
    (hr : ∀ᶠ y in 𝓝 x, ∀ p, (D.block p).LiesIn b (j.pt (F.B.base y)).val
      ((F.q i (F.B.obj y)).fil p.val)) : Big D.line := by
  obtain ⟨W,ho,hx,hp⟩ := F.eventually_periodTest_of_plucker (j := j) hi D b hr
  obtain ⟨a,ha⟩ := D.exists_ne (x := (j.pt (F.B.base x)).val) hg
  exact F.big_of_period_test (j := j) D.reg ho hx ha hp

/-- On one compactification, a nonzero comparison map of positive powers
is enough to apply the existing log pullback theorem to the chosen cover. -/
theorem rankSections_of_plucker (hi : F.B.obj x ∈ F.A i)
    (D : System T.X (F.q i (F.B.obj x)) m) (b : Basis (Fin m) ℂ V)
    (hg : ∀ p, (D.block p).Generates (j.pt (F.B.base x)).val.support)
    (hr : ∀ᶠ y in 𝓝 x, ∀ p, (D.block p).LiesIn b (j.pt (F.B.base y)).val
      ((F.q i (F.B.obj y)).fil p.val))
    {E : Set T.X} (hd : DenseRange j.hom) (he : NC T.π E) (hoff : E ⊆ (Set.range j.hom)ᶜ)
    (test : DiscTest F.B F.C.covering F.C.laws j E)
    {a d : ℕ} (ha : 0 < a) (hd' : 0 < d)
    (φ : (D.line ^ a).toMod.Hom (logCanonical T.π E ^ d).toMod) (hφ : φ ≠ 0) :
    RankSections F.B F.C.covering F.C.laws :=
  .of_log_line_map hd he hoff test (F.big_of_plucker (j := j) hi D b hg hr) ha hd' φ hφ

end SelectedFrame

#print axioms Higgs.Plucker.System.flag_eq
#print axioms Higgs.Plucker.System.flagRatios
#print axioms Higgs.big_log_of_plucker_gauss
#print axioms SelectedFrame.eventually_periodTest_of_plucker
#print axioms SelectedFrame.big_of_plucker
#print axioms SelectedFrame.rankSections_of_plucker
end Positive.Active
end
