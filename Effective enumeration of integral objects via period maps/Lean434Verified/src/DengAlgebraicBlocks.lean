import DengMarkedBlocks
import OAI.NumberTheory.Transcendence.Geo.An.StalkFlat
import OAI.NumberTheory.Transcendence.Geo.Proj.LineBC

/-! # Algebraizing the blocks and the actual logarithmic arrows

The analytic presentation below is a presentation by sums of holomorphic
lines, not a splitting or a choice of algebraic bundles. The relation matrix
and the arrows descend by GAGA; faithful flatness reflects local freeness.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.AlgebraicBlocks
variable {Y : SchFT ℂ}
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt
variable {M N : ModSh.{0,0,0} Y.X.𝒪} {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- The comparison map is part of the output. The last field lets us
recover the exact arrow, rather than just a morphism with the same ranks. -/
structure Realization (F : ModSh.{0,0,0} 𝓐) where
  alg : ModSh.{0,0,0} Y.X.𝒪
  vb : alg.VB
  u : ModSh.Map φ alg F
  bc : u.IsBC
  hom : ∀ {B : ModSh.{0,0,0} Y.X.𝒪} {C : ModSh.{0,0,0} 𝓐}, B.VB →
    ∀ v : ModSh.Map φ B C, v.IsBC → Bijective (bc.baseChange v)

section Lines
variable [Smooth Y.π] [IsProjective Y.π]

/-- Section comparison in a form which does not require any coercions
between the two scalar actions on global sections. -/
theorem sections (hN : N.FP) (v : ModSh.Map φ N G) (hv : v.IsBC)
    (t : G.Raw) (ht : G.sheets.Global t) :
    ∃! s : N.Sections, ∀ p : Y.ratPt, v p (s p.val.support ()) = t p := by
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  have bc := (comparison Y cxPt).sections _ hN hv
  let := Module.compHom N.Sections Y.π.spSections
  let := Module.compHom G.Sections (HolSheaf (Y.π.An cxPt)).holScalar
  have he := bc.bijective (by rw [cxPt,Sp.toRingHom_pt]; exact bijective_id)
  obtain ⟨s,hs⟩ := he.2 (Sheets.mkGlobal _ t ht)
  refine ⟨s,fun p => congrArg (fun w => w p ()) hs,fun r hr => he.1 ?_⟩
  rw [hs]
  ext p u
  exact hr p

/-- GAGA for maps out of a line and into any algebraic vector bundle,
with the analytification of the target given by an arbitrary comparison. -/
theorem line_hom (L : Y.X.Line) (hN : N.VB) (v : ModSh.Map φ N G) (hv : v.IsBC) :
    Bijective (((φ).isBC_mapLine L).baseChange v) := by
  let e := ModSh.lineHomEquiv L N
  have eq (j : L.toMod.Hom N) (t : (Y.holLine cxPt L).toMod.Hom G) :
      ((φ).isBC_mapLine L).baseChange v j = t ↔
        ∀ p : Y.ratPt, v p (e j p.val.support ()) = ModSh.lineCoeff t p := by
    constructor
    · rintro rfl p
      have a := ((φ).isBC_mapLine L).baseChange_apply v j p (1 : Y.X.Os p.val.support)
      change (((φ).isBC_mapLine L).baseChange v j) p (φ p 1) = _ at a
      rw [map_one] at a
      exact a.symm
    · intro hj
      apply ((φ).isBC_mapLine L).ext_hom
      intro p x
      rw [ModSh.Map.IsBC.baseChange_apply]
      change v p (j p.val.support x) = t p (φ p x)
      rw [← ModSh.lineCoeff_apply,← ModSh.lineCoeff_apply,LinearMap.map_smulₛₗ]
      exact congrArg ((φ p x) • ·) (hj p)
  have uniq (t : (Y.holLine cxPt L).toMod.Hom G) :=
    sections (hN.twist L⁻¹).fp (v.twist L⁻¹) (hv.twist L⁻¹) (ModSh.lineCoeff (M := G) t) (by
      change (G.twist ((φ).lineMap L⁻¹)).sheets.Global (ModSh.lineCoeff (M := G) t)
      rw [map_inv]
      exact Sheets.global_of_regAt fun p => ModSh.twRegOn_lineCoeff t (Set.mem_univ p))
  constructor
  · intro j k hj
    exact e.injective ((uniq _).unique ((eq j _).mp hj) ((eq k _).mp rfl))
  · intro t
    obtain ⟨s,hs,_⟩ := uniq t
    exact ⟨e.symm s,(eq _ t).mpr (by rw [e.apply_symm_apply]; exact hs)⟩

/-- A fixed algebraic line with its natural analytic comparison. -/
def line (L : Y.X.Line) : Realization (Y.holLine cxPt L).toMod where
  alg := L.toMod
  vb := L.vb
  u := (φ).mapLine L
  bc := (φ).isBC_mapLine L
  hom := line_hom L
end Lines

namespace Realization
/-- Change the analytic identification, keeping the algebraic module. -/
def transport (A : Realization F) (e : F.Equiv G) : Realization G where
  alg := A.alg
  vb := A.vb
  u := A.u.postcomp e.toHom
  bc := A.bc.postcomp _ (fun p => (e p).bijective)
  hom := by
    intro B C hB v hv
    let hb := A.bc.postcomp e.toHom (fun p => (e p).bijective)
    have eq (j : A.alg.Hom B) :
        (hb.baseChange v j).comp e.toHom = A.bc.baseChange v j := by
      apply A.bc.ext_hom
      intro p x
      exact (hb.baseChange_apply v j p x).trans (A.bc.baseChange_apply v j p x).symm
    constructor
    · intro i j hij
      apply (A.hom hB v hv).1
      rw [← eq,← eq,hij]
    · intro t
      obtain ⟨j,hj⟩ := (A.hom hB v hv).2 (t.comp e.toHom)
      refine ⟨j,hb.ext_hom fun p x => ?_⟩
      exact congrArg (fun k => k.stalk p (A.u p x)) ((eq j).trans hj)

section Sum
variable {ι : Type} [Finite ι] {P : ι → ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (A : ∀ i, Realization (P i))

theorem pi_bc : (ModSh.Map.piMap fun i => (A i).u).IsBC :=
  fun p => IsBC.pi (fun i => (A i).bc p)

theorem pi_single [DecidableEq ι] (i : ι) :
    (A i).bc.baseChange (ModSh.Map.piMap fun k => (A k).u)
      (ModSh.single (fun k => (A k).alg) i) = ModSh.single P i := by
  apply (A i).bc.ext_hom
  intro p x
  rw [ModSh.Map.IsBC.baseChange_apply]
  funext k
  rw [ModSh.Map.piMap_apply]
  by_cases h : k = i
  · subst k; simp
  · simp [h]

/-- Finite sums include the rank-zero block. -/
def sum : Realization (ModSh.pi P) where
  alg := ModSh.pi fun i => (A i).alg
  vb := ModSh.VB.pi fun i => (A i).vb
  u := ModSh.Map.piMap fun i => (A i).u
  bc := pi_bc A
  hom := by
    classical
    intro B C hB v hv
    have col (j : (ModSh.pi fun i => (A i).alg).Hom B) (i : ι) :
        (A i).bc.baseChange v (j.comp (ModSh.single (fun k => (A k).alg) i)) =
          ((pi_bc A).baseChange v j).comp (ModSh.single P i) := by
      rw [ModSh.Map.IsBC.baseChange_comp _ (pi_bc A),pi_single]
    constructor
    · intro j k hjk
      apply ModSh.Hom.pi_ext
      intro i
      apply ((A i).hom hB v hv).1
      rw [col,col,hjk]
    · intro t
      choose a ha using fun i => ((A i).hom hB v hv).2 (t.comp (ModSh.single P i))
      refine ⟨ModSh.Hom.lsum a,ModSh.Hom.pi_ext (fun i => ?_)⟩
      rw [← col,ModSh.Hom.lsum_single,ha]
end Sum
end Realization

/-- No algebraic model for any of these summands is required as input. -/
def holLine [Smooth Y.π] [IsProjective Y.π] (L : HolLine Y.ratPt) : Realization L.toMod :=
  let h := AnalyticLine.algebraize Y L
  (line (Y := Y) h.choose).transport (Classical.choice
    (LineBundle.isomorphic_iff_equiv.mp h.choose_spec))

/-- Compatibility of stalkwise scalar extension with tensor products. -/
theorem tensor_bc (hM : M.VB) (hN : N.VB) {u : ModSh.Map φ M F} {v : ModSh.Map φ N G}
    (hu : u.IsBC) (hv : v.IsBC) : (u.tensor v).IsBC := by
  intro p
  let x := p.val.support
  let := (hM x).free
  let := (hN x).free
  let a := Module.Free.chooseBasis (Y.X.𝒪 x) (M x)
  let b := Module.Free.chooseBasis (Y.X.𝒪 x) (N x)
  apply IsBC.of_basis (a.tensorProduct b) (((hu p).basis a).tensorProduct ((hv p).basis b))
    ((u.tensor v) p)
  rintro ⟨i,j⟩
  simp only [Module.Basis.tensorProduct_apply,IsBC.basis_apply]
  exact ModSh.Map.tensor_tmul u v p _ _

/-- Analytic local freeness reflects along the comparison of finite
presentations: first at the closed points and then by generization. -/
theorem vb_of_bc [Smooth Y.π] (hM : M.FP) {u : ModSh.Map φ M F} (hu : u.IsBC)
    (hF : F.VB) : M.VB := by
  intro x
  obtain ⟨p,hp⟩ := exists_specializes Y cxPt x
  suffices h : M.VBAt p.val.support from (h.eventually.filter_mono hp).self_of_nhds
  let : IsLocalRing (Y.X.𝒪 p.val.support) := inferInstanceAs (IsLocalRing (Y.X.Os p.val.support))
  apply (hM p.val.support).vbAt_of_flat
  let R := Y.X.𝒪 p.val.support
  let S := (HolSheaf Y.ratPt) p
  let : Algebra R S := (φ p).toAlgebra
  have hf : (φ p).FaithfullyFlat :=
    RingHom.FaithfullyFlat.stableUnderComposition _ _ (Y.π.faithfullyFlat_anOs p)
      (RingHom.FaithfullyFlat.of_bijective (Y.π.bijective_anHol p))
  let : Module.FaithfullyFlat R S := RingHom.faithfullyFlat_algebraMap_iff.mp hf
  have hb : IsBC (M := M p.val.support) (N := F p) (algebraMap R S) (u p) := hu p
  let : Module.Free S (F p) := (hF p).free
  let := Module.Flat.of_linearEquiv hb.equiv
  exact Module.Flat.of_flat_tensorProduct R (M p.val.support) S

section Cokernel
variable {H : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (A : Realization F) (B : Realization G)
    (a : F.Hom G) (b : G.Hom H) (ex : ∀ p, Exact (a p) (b p))
    (r : A.alg.Hom B.alg) (hr : A.bc.baseChange B.u r = a)

include hr ex in
theorem relation_zero (p : Y.ratPt) :
    r.range p.val.support ≤ LinearMap.ker ((B.u.postcomp b) p) := by
  rintro _ ⟨x,rfl⟩
  change b p (B.u p (r p.val.support x)) = 0
  refine (congrArg (b p) (A.bc.baseChange_apply B.u r p x).symm).trans ?_
  rw [hr]
  exact (ex p).apply_apply_eq_zero _

/-- Descend the quotient comparison itself, not only its stalk dimensions. -/
def cokerMap : ModSh.Map φ r.range.quotient H where
  stalk p := (r.range p.val.support).liftQ ((B.u.postcomp b) p)
    (relation_zero A B a b ex r hr p)
  good := by
    apply ((TopSite.map (Y.π.anSupport cxPt)).pull_map r.range.mkQ.good).of_surjective
      (fun p => r.range.mkQ_surjective p.val.support)
    exact (B.u.postcomp b).good

theorem coker_bc (sur : ∀ p, Surjective (b p)) :
    (cokerMap A B a b ex r hr).IsBC := by
  intro p
  apply IsBC.of_right_exact (r p.val.support) (r.range.mkQ p.val.support) (a p) (b p)
    (A.u p) (B.u p) ((cokerMap A B a b ex r hr) p) _ _
    (LinearMap.exact_map_mkQ_range _) (r.range.mkQ_surjective _) (ex p) (sur p) (A.bc p) (B.bc p)
  · intro x; rw [← hr]; exact A.bc.baseChange_apply _ _ _ _
  · intro x; rfl

/-- Full faithfulness passes to a presented source, since the *actual*
relations are annihilated after descent. -/
theorem coker_hom (sur : ∀ p, Surjective (b p))
    {C : ModSh.{0,0,0} (HolSheaf Y.ratPt)} (hN : N.VB) (v : ModSh.Map φ N C) (hv : v.IsBC) :
    Bijective ((coker_bc A B a b ex r hr sur).baseChange v) := by
  let u := cokerMap A B a b ex r hr
  let hu := coker_bc A B a b ex r hr sur
  have hb : B.bc.baseChange u r.range.mkQ = b := by
    apply B.bc.ext_hom
    intro p x
    exact B.bc.baseChange_apply u _ p x
  have eq (j : r.range.quotient.Hom N) :
      B.bc.baseChange v (j.comp r.range.mkQ) = (hu.baseChange v j).comp b := by
    rw [B.bc.baseChange_comp hu,hb]
  constructor
  · intro i j hij
    have he : i.comp r.range.mkQ = j.comp r.range.mkQ := by
      apply (B.hom hN v hv).1
      rw [eq,eq,hij]
    refine ModSh.Hom.ext (funext fun p => LinearMap.ext fun x => ?_)
    obtain ⟨y,rfl⟩ := r.range.mkQ_surjective p x
    exact congrArg (fun k => k.stalk p y) he
  · intro t
    obtain ⟨j,hj⟩ := (B.hom hN v hv).2 (t.comp b)
    have hz : r.range ≤ j.ker := by
      apply (r.range_le_ker_iff _).mpr
      apply (A.hom hN v hv).1
      rw [A.bc.baseChange_comp B.bc,hj,hr]
      apply A.bc.ext_hom
      intro p x
      rw [A.bc.baseChange_apply]
      change t p (b p (a p (A.u p x))) = v p 0
      rw [(ex p).apply_apply_eq_zero,map_zero,map_zero]
    let k := r.range.liftQ j hz
    have hk : (hu.baseChange v k).comp b = t.comp b := by
      rw [← eq,ModSh.Sub.liftQ_comp_mkQ,hj]
    refine ⟨k,ModSh.Hom.ext (funext fun p => LinearMap.ext fun x => ?_)⟩
    obtain ⟨y,rfl⟩ := sur p x
    exact congrArg (fun g => g.stalk p y) hk

/-- The algebraic quotient need not split. Its local freeness follows
from the analytic quotient, not from a rank or flatness hypothesis on `r`. -/
def cokernel [Smooth Y.π] (hH : H.VB) (sur : ∀ p, Surjective (b p)) : Realization H := by
  let := LocallyOfFiniteType.isLocallyNoetherian Y.π
  obtain ⟨k,hk⟩ := Classical.indefiniteDescription _ ((A.hom B.vb B.u B.bc).2 a)
  have hu := coker_bc A B a b ex k hk sur
  exact ⟨k.range.quotient,vb_of_bc (ModSh.FP.coker k A.vb.fp.qc B.vb.fp) hu hH,
    cokerMap A B a b ex k hk,hu,coker_hom A B a b ex k hk sur⟩
end Cokernel

/-- A global, purely holomorphic presentation. Neither the generators
nor the relations are required to be free with trivial twisting. -/
structure Presentation (F : ModSh.{0,0,0} 𝓐) where
  rels : ℕ
  gens : ℕ
  L : Fin rels → HolLine Y.ratPt
  K : Fin gens → HolLine Y.ratPt
  a : (ModSh.pi fun i => (L i).toMod).Hom (ModSh.pi fun i => (K i).toMod)
  b : (ModSh.pi fun i => (K i).toMod).Hom F
  exactAt : ∀ p, Exact (a p) (b p)
  onto : ∀ p, Surjective (b p)

def Presentation.realize [Smooth Y.π] [IsProjective Y.π] (P : Presentation F) (hb : F.VB) :
    Realization F :=
  cokernel (Realization.sum fun i => holLine (P.L i)) (Realization.sum fun i => holLine (P.K i))
    P.a P.b P.exactAt hb P.onto

open MetricCocycle TorsionDet

/-- Analytic version of the marking: no algebraic extension is assumed. -/
def LowerFrames (D : Set Y.X) (L : HolLine (Off D)) (w : Off D → ℝ)
    (A : HolLine Y.ratPt) : Prop :=
  ∃ f : Off D → ℂ, ∀ y : Y.ratPt, ∃ (V : Set Y.ratPt) (u : (HolSheaf Y.ratPt).Rawˣ)
    (v : (HolSheaf (Off D)).Rawˣ), IsOpen V ∧ y ∈ V ∧ (∀ z ∈ V, A.RegAt z u) ∧
      (∀ p : Off D, p.val ∈ V → L.RegAt p v ∧ vals v.val p = f p * vals u.val p.val) ∧
      TopIdentify.Lower D V (MetricCocycle.length w v)

/-- The reciprocal bounds are preserved when the analytic representative
changes. Only the marking factor on the complement changes. -/
theorem LowerFrames.change {D : Set Y.X} {L : HolLine (Off D)} {w : Off D → ℝ}
    {A B : HolLine Y.ratPt} (h : LowerFrames D L w A) (e : A.Isomorphic B) : LowerFrames D L w B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨t,ht⟩ := e
  refine ⟨fun p => f p / vals t.val p.val,fun y => ?_⟩
  obtain ⟨V,u,v,ho,hy,hu,hv,ha⟩ := hf y
  refine ⟨V,t * u,v,ho,hy,?_,?_,ha⟩
  · intro z hz
    rw [← ht]
    exact LineBundle.regAt_principal_mul.mpr (hu z hz)
  · intro p hp
    refine ⟨(hv p hp).1,?_⟩
    rw [(hv p hp).2,Units.val_mul,map_mul,Pi.mul_apply,← mul_assoc,div_mul_cancel₀ _ (vals_ne t _)]

/-- The same one-sided condition for the analytification of a line. -/
def LowerLine (D : Set Y.X) (L : HolLine (Off D)) (w : Off D → ℝ) (N : Y.X.Line) : Prop :=
  ∃ f, Presents D L N f (fun V v => TopIdentify.Lower D V (MetricCocycle.length w v))

theorem rank_line [IsIntegral Y.X] (L : Y.X.Line) : genericRank L.toMod = 1 := by
  let : Field (Y.X.𝒪 (genericPoint Y.X)) := inferInstanceAs (Field Y.X.Fn)
  exact Module.finrank_self _

/-- A representative of the very same algebraic line carries the original
marking, including the metric estimates, not just its restriction class. -/
theorem marked_representative [IsIntegral Y.X] {D : Set Y.X} {L : HolLine (Off D)}
    {w : Off D → ℝ} {N : Y.X.Line} (h : LowerLine D L w N) :
    LowerLine D L w (TopIdentify.representative N.vb (rank_line (Y := Y) N)) := by
  let e := (TopIdentify.realization N.vb (rank_line (Y := Y) N)).symm
  exact LowerFrames.change (A := Y.holLine cxPt N) h
    ((φ).isomorphic_lineMap (LineBundle.isomorphic_iff_equiv.mpr ⟨e⟩))

/-- Local matrices of an analytic morphism, expressed on stalks. No
regularity is used outside the indicated open of each chart. -/
structure LocalArrow (F G : ModSh.{0,0,0} 𝓐) where
  Index : Type
  U : Index → Set Y.ratPt
  isOpen : ∀ i, IsOpen (U i)
  cover : ∀ p, ∃ i, p ∈ U i
  map : Index → ∀ p, F p →ₗ[(HolSheaf Y.ratPt) p] G p
  hol : ∀ i, F.HomRegOn G (U i) (map i)
  overlap : ∀ i j p, p ∈ U i → p ∈ U j → map i p = map j p

namespace LocalArrow
variable (t : LocalArrow F G)

def glue : F.Hom G := by
  let m := fun p => t.map (t.cover p).choose p
  suffices h : F.HomRegOn G Set.univ m from h.hom
  intro p _ s hs
  let i := (t.cover p).choose
  have he : F.HomRegOn G (t.U i) m := (t.hol i).congr_of_isOpen (t.isOpen i)
    (fun q hq => t.overlap _ _ _ hq (t.cover q).choose_spec)
  exact he (t.cover p).choose_spec hs

theorem glue_eq (i : t.Index) (p : Y.ratPt) (hp : p ∈ t.U i) :
    t.glue p = t.map i p := t.overlap _ _ p (t.cover p).choose_spec hp

/-- Full faithfulness for a logarithmic arrow. The comparison on the
second tensor factor is canonical, not an unspecified target bundle. -/
theorem descend (A : Realization F) (B : Realization G) (hM : M.VB)
    (θ : LocalArrow F (G.tensor ((φ).pullMod M))) :
    ∃! j : A.alg.Hom (B.alg.tensor M),
      A.bc.baseChange (B.u.tensor ((φ).unitMod M)) j = θ.glue := by
  have he := A.hom (B.vb.tensor hM) _ (tensor_bc B.vb hM B.bc ((φ).isBC_unitMod M))
  obtain ⟨j,hj⟩ := he.2 θ.glue
  exact ⟨j,hj,fun k hk => he.1 (hk.trans hj.symm)⟩

/-- Specialize comparison to a local representative without unfolding the
analytic tensor product or the choice of the covering chart. -/
theorem on_chart {u : ModSh.Map φ M F} (hu : u.IsBC) (v : ModSh.Map φ N G)
    (j : M.Hom N) (hj : hu.baseChange v j = t.glue) (k : t.Index) (p : Y.ratPt)
    (hp : p ∈ t.U k) (x : M p.val.support) : t.map k p (u p x) = v p (j p.val.support x) := by
  rw [← t.glue_eq k p hp,← hj]
  exact hu.baseChange_apply v j p x
end LocalArrow

/-- Input over the complex manifold only. The lower blocks are *not*
assumed to split as sums of lines. No presentation is needed at the top. -/
structure AnalyticGrading (D : Set Y.X) (l : ℕ) where
  P : Fin (l+2) → ModSh.{0,0,0} 𝓐
  vb : ∀ i : Fin (l+1), (P i.castSucc).VB
  pres : ∀ i : Fin (l+1), Nonempty (Presentation (P i.castSucc))
  top : HolLine Y.ratPt
  identify : top.toMod.Equiv (P (Fin.last (l+1)))
  θ : ∀ i : Fin (l+1), LocalArrow (P i.succ)
    ((P i.castSucc).tensor ((φ).pullMod (logCotangent Y.π D)))

namespace AnalyticGrading
variable [Smooth Y.π] [IsProjective Y.π] {l : ℕ} {D : Set Y.X} (T : AnalyticGrading D l)

def models : ∀ i, Realization (T.P i) :=
  Fin.lastCases (motive := fun i => Realization (T.P i))
    ((holLine T.top).transport T.identify)
    (fun j => (Classical.choice (T.pres j)).realize (T.vb j))

theorem top_eq : (T.models (Fin.last (l+1))).alg = (AnalyticLine.algebraize Y T.top).choose.toMod := by
  unfold models
  rw [Fin.lastCases_last]
  rfl

theorem top_mark [IsIntegral Y.X] {L : HolLine (Off D)} {w : Off D → ℝ}
    (hm : LowerFrames D L w T.top) :
    ∃ r : genericRank (T.models (Fin.last (l+1))).alg = 1,
      LowerLine D L w (TopIdentify.representative (T.models (Fin.last (l+1))).vb r) := by
  let A := T.models (Fin.last (l+1))
  let N := (AnalyticLine.algebraize Y T.top).choose
  have hN : LowerLine D L w N := hm.change (AnalyticLine.algebraize Y T.top).choose_spec.symm
  suffices h : ∀ (Q : ModSh.{0,0,0} Y.X.𝒪) (hb : Q.VB), Q = N.toMod →
      ∃ r : genericRank Q = 1, LowerLine D L w (TopIdentify.representative hb r) from
    h A.alg A.vb T.top_eq
  rintro _ _ rfl
  exact ⟨rank_line (Y := Y) N,marked_representative hN⟩

/-- The adjacent morphism is determined by the analytic chart data. -/
def arrow (hM : (logCotangent Y.π D).VB) (i : Fin (l+1)) :
    (T.models i.succ).alg.Hom ((T.models i.castSucc).alg.tensor (logCotangent Y.π D)) :=
  (LocalArrow.descend (T.models i.succ) (T.models i.castSucc) hM (T.θ i)).exists.choose

theorem arrow_eq (hM : (logCotangent Y.π D).VB) (i : Fin (l+1)) :
    (T.models i.succ).bc.baseChange
      ((T.models i.castSucc).u.tensor ((φ).unitMod (logCotangent Y.π D))) (T.arrow hM i) =
        (T.θ i).glue :=
  (LocalArrow.descend (T.models i.succ) (T.models i.castSucc) hM (T.θ i)).exists.choose_spec

/-- The full algebraic descent on an arbitrary smooth projective model,
before specializing the analytic marking to the Griffiths metric. -/
structure Descent (T : AnalyticGrading D l) (L : HolLine (Off D)) (w : Off D → ℝ)
    [IsIntegral Y.X] where
  Q : Fin (l+2) → ModSh.{0,0,0} Y.X.𝒪
  vb : ∀ i, (Q i).VB
  θ : ∀ i : Fin (l+1), (Q i.succ).Hom ((Q i.castSucc).tensor (logCotangent Y.π D))
  rank : genericRank (Q (Fin.last (l+1))) = 1
  marked : LowerLine D L w (TopIdentify.representative (vb _) rank)
  u : ∀ i, ModSh.Map φ (Q i) (T.P i)
  bc : ∀ i, (u i).IsBC
  arrows : ∀ i : Fin (l+1),
    (bc i.succ).baseChange ((u i.castSucc).tensor ((φ).unitMod (logCotangent Y.π D))) (θ i) =
      (T.θ i).glue

def descend [IsIntegral Y.X] {L : HolLine (Off D)} {w : Off D → ℝ}
    (hm : LowerFrames D L w T.top) (hM : (logCotangent Y.π D).VB) : T.Descent L w where
  Q := fun i => (T.models i).alg
  vb := fun i => (T.models i).vb
  θ := T.arrow hM
  rank := (T.top_mark hm).choose
  marked := (T.top_mark hm).choose_spec
  u := fun i => (T.models i).u
  bc := fun i => (T.models i).bc
  arrows := T.arrow_eq hM
end AnalyticGrading
end Positive.Active.Deng.AlgebraicBlocks

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech Bridge434.Jac
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral
  SheetModel.smooth SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))

open scoped TensorProduct
open Restriction Deng.TorsionDet Deng.MetricCocycle
variable {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
open Deng.AlgebraicBlocks
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "M₁" => logCotangent X.T.B.Z.π D₁
local notation "φ₁" => X.T.B.Z.π.anHolMap cxPt

/-- The analytic and algebraic graded bundles are identified on every
block. Each algebraic arrow pulls back to the prescribed holomorphic one. -/
structure BlockComparison (T : AnalyticGrading (Y := Z₁) D₁ l) (A : X.MarkedGrading h n) where
  u : ∀ i, ModSh.Map φ₁ (A.Q i) (T.P i)
  bc : ∀ i, (u i).IsBC
  arrows : ∀ i : Fin (l+1),
    (bc i.succ).baseChange ((u i.castSucc).tensor ((φ₁).unitMod M₁)) (A.θ i) = (T.θ i).glue

/-- Equality with the input on *each chart*, including boundary stalks. -/
theorem BlockComparison.on_chart {T : AnalyticGrading (Y := Z₁) D₁ l}
    {A : X.MarkedGrading h n} (c : X.BlockComparison h T A) (i : Fin (l+1))
    (k : (T.θ i).Index) (p : (Z₁).ratPt) (hp : p ∈ (T.θ i).U k)
    (x : A.Q i.succ p.val.support) :
    (T.θ i).map k p (c.u i.succ p x) =
      ((c.u i.castSucc).tensor ((φ₁).unitMod M₁)) p (A.θ i p.val.support x) :=
  (T.θ i).on_chart (c.bc i.succ) ((c.u i.castSucc).tensor ((φ₁).unitMod M₁))
    (A.θ i) (c.arrows i) k p hp x

/-- The only marking test here is on holomorphic frames; it does not
quantify over an algebraic prolongation. -/
def TopFrames (T : AnalyticGrading (Y := Z₁) D₁ l) (n : ℕ) : Prop :=
  AlgebraicBlocks.LowerFrames D₁ (X.r.griffithsLine h X.T.B ^ n)
    (X.r.resolvedWeight h X.W X.T.B ^ n) T.top

/-- A comparison with a known extension needs only its lower bound. -/
theorem topFrames_of_lower {T : AnalyticGrading (Y := Z₁) D₁ l} {N : (Z₁).X.Line}
    (hm : X.r.LowerTop h X.W X.T.B n N) (e : ((Z₁).holLine cxPt N).toMod.Equiv
      (T.P (Fin.last (l+1)))) : X.TopFrames h T n :=
  AlgebraicBlocks.LowerFrames.change (A := (Z₁).holLine cxPt N) (B := T.top)
    (D := D₁) (L := X.r.griffithsLine h X.T.B ^ n) (w := X.r.resolvedWeight h X.W X.T.B ^ n)
    hm (LineBundle.isomorphic_iff_equiv.mpr ⟨e.trans T.identify.symm⟩)

/-- Compatibility with the older, two-sided marking. -/
theorem topFrames_of_marked {T : AnalyticGrading (Y := Z₁) D₁ l} {N : (Z₁).X.Line}
    (hm : X.r.MarkedTop h X.W X.T.B n N) (e : ((Z₁).holLine cxPt N).toMod.Equiv
      (T.P (Fin.last (l+1)))) : X.TopFrames h T n :=
  X.topFrames_of_lower h (T := T) (X.r.lowerTop_of_marked h X.W X.T.B hm) e

/-- Package the descended blocks using their direct sum as total bundle. -/
private def packDescent (T : AnalyticGrading (Y := Z₁) D₁ l)
    (B : T.Descent (X.r.griffithsLine h X.T.B ^ n) (X.r.resolvedWeight h X.W X.T.B ^ n)) :
    Σ A : X.MarkedGrading h n, X.BlockComparison h T A := by
  let e : (ModSh.pi B.Q).Equiv (ModSh.pi B.Q) := .refl _
  let θ : ∀ i : Fin (l+1), (B.Q i.succ).Hom ((B.Q i.castSucc).tensor M₁) := B.θ
  have hr : genericRank (B.Q (Fin.last (l+1))) = 1 := B.rank
  have htop : X.r.LowerTop h X.W X.T.B n
      (TopIdentify.representative (vb_of_split (ModSh.VB.pi B.vb) e _) hr) := by
    unfold LowerTop
    exact B.marked
  let A : X.MarkedGrading h n := ⟨ModSh.pi B.Q,B.Q,ModSh.VB.pi B.vb,e,θ,hr,htop⟩
  exact ⟨A,⟨B.u,B.bc,B.arrows⟩⟩

/-- Construct the split algebraic total and all adjacent arrows at once.
No `Q`, splitting, algebraic Higgs field, rank test or algebraic top
representative occurs in the hypotheses. -/
def algebraicBlocks (T : AnalyticGrading (Y := Z₁) D₁ l) (hm : X.TopFrames h T n) :
    Σ A : X.MarkedGrading h n, X.BlockComparison h T A := by
  let B := T.descend (L := X.r.griffithsLine h X.T.B ^ n)
    (w := X.r.resolvedWeight h X.W X.T.B ^ n) hm (sncn_of_dim X.T.B.active_snc).logCot.vb
  exact X.packDescent h (n := n) T B

end Positive.Active.SelectedFrame.SectionModel
end
