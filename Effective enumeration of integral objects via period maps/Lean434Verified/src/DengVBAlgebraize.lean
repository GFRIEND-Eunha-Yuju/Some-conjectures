import DengFinitePresent
import DengGradedFrame
import DengReadCertificate
import OAI.NumberTheory.Transcendence.PeriodRelations.Proper.SerreVanishing
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleQC

/-! # Projective comparison for vector bundles and analytic filtrations

`QC.GAGA.absolute` compares cohomology of algebraic FP modules. It does not
supply a model for an arbitrary holomorphic bundle. Here the full faithfulness
step uses an algebraic ample twist and GAGA on columns. The existence step for
filtered bundles only requires analytic generators for the ambient sheaf.
For the actual incidence flag with jumps of size at most one, generation
itself follows from the flag, projective comparison and Serre vanishing.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Function Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.AlgebraicBlocks
open FinitePresent
namespace VBAlgebraize
variable {Y : SchFT ℂ}
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt
variable {M N : ModSh.{0,0,0} Y.X.𝒪} {F G : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
  [IsProjective Y.π]

/-- A finite epimorphism of algebraic modules, with no assumed resolution. -/
theorem cover (hM : M.FP) : ∃ (n : ℕ) (L : Fin n → Y.X.Line)
    (b : (ModSh.pi fun i ↦ (L i).toMod).Hom M), ∀ x, Surjective (b x) := by
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple Y.π
  have := hA.compactSpace
  obtain ⟨_,hg⟩ := (hA.eventually_generated hM.qc hM.ft).exists
  exact finite_columns hM.ft (lineSpan_of_generated hg)

/-- Push generating columns across an arbitrary stalkwise base change. -/
theorem analytic_span (hM : M.FP) {u : ModSh.Map φ M F} (hu : u.IsBC)
    (p : Y.ratPt) : lineSpan F p = ⊤ := by
  obtain ⟨A,hA⟩ := IsProjective.exists_isAmple Y.π
  obtain ⟨_,hg⟩ := (hA.eventually_generated hM.qc hM.ft).exists
  have hs := (hu p).span (value (M := M) p.val.support) (lineSpan_of_generated hg _)
  refine top_unique (hs.ge.trans (Submodule.span_mono ?_))
  rintro _ ⟨⟨L,j⟩,rfl⟩
  refine ⟨⟨Y.holLine cxPt L, ((φ).isBC_mapLine L).baseChange u j⟩,?_⟩
  have e := ((φ).isBC_mapLine L).baseChange_apply u j p (1 : Y.X.Os p.val.support)
  change (((φ).isBC_mapLine L).baseChange u j) p (φ p 1) = _ at e
  rw [map_one] at e
  exact e

variable [Smooth Y.π]

/-- It suffices to test equality after comparison on the closed points,
even if the source is a coherent sheaf of relations, not locally free. -/
theorem eq_of_compare (hM : M.FP) (hN : N.VB) {v : ModSh.Map φ N G} (hv : v.IsBC)
    {j k : M.Hom N} (h : ∀ (p : Y.ratPt) (z : M p.val.support),
      v p (j p.val.support z) = v p (k p.val.support z)) : j = k := by
  obtain ⟨n,L,b,hb⟩ := cover (Y := Y) hM
  let B := Realization.sum (fun i ↦ line (Y := Y) (L i))
  have he : j.comp b = k.comp b := by
    apply (B.hom hN v hv).1
    apply B.bc.ext_hom
    intro p z
    rw [B.bc.baseChange_apply,B.bc.baseChange_apply]
    exact h p (b p.val.support z)
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun z ↦ ?_)
  obtain ⟨y,rfl⟩ := hb x z
  exact congrArg (fun a ↦ a.stalk x y) he

/-- Descent through a sheaf epimorphism. The descended maps of stalks are
regular because sections of the quotient lift locally. -/
private theorem descend_epi {X : Type} [TopologicalSpace X] {R : RingSh.{0} (TopSite X)}
    {P Q W : ModSh.{0,0,0} R} (b : P.Hom Q) (hb : ∀ x, Surjective (b x))
    (a : P.Hom W) (h : b.ker ≤ a.ker) : ∃ j : Q.Hom W, j.comp b = a := by
  choose j hj using fun x ↦ QC.exists_desc_of_ker_le (p := b x) (f := a x) (hb x) (h x)
  refine ⟨⟨j,?_⟩,ModSh.Hom.ext (funext hj)⟩
  apply b.good.of_surjective hb
  have e : (fun x z ↦ j x (b x z)) = fun x z ↦ a x z :=
    funext fun x ↦ funext fun z ↦ LinearMap.congr_fun (hj x) z
  rw [e]
  exact a.good

/-- Full faithfulness from *any* algebraic FP source into a bundle, not
only from a chosen sum of lines or from its chosen quotient model. -/
theorem hom_bijective (hM : M.FP) {u : ModSh.Map φ M F} (hu : u.IsBC)
    (hN : N.VB) (v : ModSh.Map φ N G) (hv : v.IsBC) : Bijective (hu.baseChange v) := by
  constructor
  · intro j k e
    apply eq_of_compare hM hN hv
    intro p z
    refine (hu.baseChange_apply v j p z).symm.trans ?_
    rw [e]
    exact hu.baseChange_apply v k p z
  intro t
  let := LocallyOfFiniteType.isLocallyNoetherian Y.π
  obtain ⟨n,L,b,hb⟩ := cover (Y := Y) hM
  let B := Realization.sum (fun i ↦ line (Y := Y) (L i))
  obtain ⟨a,ha⟩ := (B.hom hN v hv).2 (t.comp (B.bc.baseChange u b))
  have ev (p : Y.ratPt) (z : B.alg p.val.support) :
      v p (a p.val.support z) = t p (u p (b p.val.support z)) := by
    refine (B.bc.baseChange_apply v a p z).symm.trans ?_
    rw [ha]
    exact congrArg (t p) (B.bc.baseChange_apply u b p z)
  have ez : a.comp b.ker.subtype = 0 := by
    apply eq_of_compare (ModSh.FP.ker b B.vb.fp hM.qc) hN hv
    intro p z
    change v p (a p.val.support z.val) = v p 0
    rw [ev, show b p.val.support z.val = 0 from z.property,map_zero,map_zero,map_zero]
  have hk : b.ker ≤ a.ker := by
    rw [← b.ker.range_subtype]
    exact (b.ker.subtype.range_le_ker_iff _).mpr ez
  obtain ⟨j,hj⟩ := descend_epi b hb a hk
  refine ⟨j,hu.ext_hom fun p z ↦ ?_⟩
  obtain ⟨y,rfl⟩ := hb p.val.support z
  rw [hu.baseChange_apply]
  exact (congrArg (fun a' ↦ v p (a'.stalk p.val.support y)) hj).trans (ev p y)

/-- Keep the given FP module itself. The analytic bundle supplies local
freeness by faithfully flat descent, and no Hom comparison is an input. -/
def ofFP (hM : M.FP) {u : ModSh.Map φ M F} (hu : u.IsBC) (hF : F.VB) : Realization F :=
  ⟨M,vb_of_bc hM hu hF,u,hu,hom_bijective hM hu⟩

/-- A compatible family of logarithmic arrows descends uniquely on the
*given* coherent models. The source need not even be a vector bundle.
The universal property refers to the input charts, not to a chosen gluing. -/
theorem descend_charts {K : ModSh.{0,0,0} Y.X.𝒪} (hM : M.FP) (hN : N.FP)
    {u : ModSh.Map φ M F} {v : ModSh.Map φ N G} (hu : u.IsBC) (hv : v.IsBC)
    (hG : G.VB) (hK : K.VB) (θ : LocalArrow F (G.tensor ((φ).pullMod K))) :
    ∃! j : M.Hom (N.tensor K), ∀ i p, p ∈ θ.U i → ∀ x : M p.val.support,
      θ.map i p (u p x) = (v.tensor ((φ).unitMod K)) p (j p.val.support x) := by
  have hn := vb_of_bc hN hv hG
  let w := v.tensor ((φ).unitMod K)
  have hw : w.IsBC := tensor_bc hn hK hv ((φ).isBC_unitMod K)
  have hf := hom_bijective hM hu (hn.tensor hK) w hw
  obtain ⟨j,hj⟩ := hf.2 θ.glue
  refine ⟨j,θ.on_chart hu w j hj,fun k hk ↦ hf.1 ?_⟩
  rw [hj]
  apply hu.ext_hom
  intro p x
  obtain ⟨i,hi⟩ := θ.cover p
  rw [hu.baseChange_apply,θ.glue_eq i p hi]
  exact (hk i p hi x).symm

/-- The canonical analytification case, with an arbitrary analytic identification. -/
def ofEquiv (hM : M.FP) (e : ((φ).pullMod M).Equiv F) (hF : F.VB) : Realization F :=
  ofFP hM (((φ).isBC_unitMod M).postcomp e.toHom (fun p ↦ (e p).bijective)) hF

omit [IsProjective Y.π] in
/-- In particular the canonical module is locally free iff its analytification is. -/
theorem vb_iff (hM : M.FP) : M.VB ↔ ((φ).pullMod M).VB :=
  ⟨((φ).isBC_unitMod M).vb, vb_of_bc hM ((φ).isBC_unitMod M)⟩

/-- Existence of a coherent model is equivalent to a purely analytic generation
condition. This statement does not assume full faithfulness or local freeness
of any candidate model. -/
theorem model_iff (hF : F.VB) :
    (∃ M : ModSh.{0,0,0} Y.X.𝒪, M.FP ∧ Nonempty (((φ).pullMod M).Equiv F)) ↔
      ∀ p, lineSpan F p = ⊤ := by
  constructor
  · rintro ⟨M,hM,⟨e⟩⟩
    exact analytic_span hM (((φ).isBC_unitMod M).postcomp e.toHom (fun p ↦ (e p).bijective))
  intro h
  obtain ⟨P⟩ := (presentation_iff_lineSpan hF).mpr h
  let A := P.realize hF
  exact ⟨A.alg,A.vb.fp,⟨((φ).isBC_unitMod A.alg).liftEquiv A.bc⟩⟩

section Extensions
open CategoryTheory.Limits
open OAI.NumberTheory.Transcendence.PeriodRelations.Proper
variable {H : ModSh.{0,0,0} (HolSheaf Y.ratPt)}

/-- One common twist generates the two end terms and kills the actual
analytic obstruction to lifting sections from the right. -/
theorem common_twist (A : Realization F) (B : Realization G) :
    ∃ L : HolLine Y.ratPt, (F.twist L).Generated ∧ (G.twist L).Generated ∧
      Subsingleton ((F.twist L).H 1) := by
  have := IsProjective.isProper Y.π
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple Y.π
  obtain ⟨ι,hι,g,hg,_⟩ := hL.exists_closed
  let K := g.lineMap (PSpace.O1 ι)
  have hK : K.IsAmple :=
    (show K.IsVeryAmple Y.π from ⟨ι,hι,g,inferInstance,.refl _⟩).isAmple
  obtain ⟨n,ha,hb,hv⟩ := ((hK.eventually_generated A.vb.fp.qc A.vb.ft).and
    ((hK.eventually_generated B.vb.fp.qc B.vb.ft).and
      (Twists.vanishing_affine Y.π g A.vb.fp))).exists
  refine ⟨(φ).lineMap (K ^ n), (A.bc.twist _).isPullOn.generatedOn (U := Set.univ) (fun _ _ ↦ trivial) ha,
    (B.bc.twist _).isPullOn.generatedOn (U := Set.univ) (fun _ _ ↦ trivial) hb, ?_⟩
  let : QC.GAGA := @QC.GAGA.assemblyStep RungeVanishing.assemblyStep
  let := (A.alg.twist (K ^ n)).scalar Y.π.spSections
  let := (F.twist ((φ).lineMap (K ^ n))).scalar (HolSheaf (Y.π.An cxPt)).holScalar
  have hc := (comparison Y cxPt).module _ (A.vb.twist (K ^ n)).fp (A.bc.twist _) 1
  have he := hc.bijective (by rw [cxPt,Sp.toRingHom_pt]; exact bijective_id)
  have : Subsingleton ((A.alg.twist (K ^ n)).H 1) := hv 1 (by decide)
  exact he.2.subsingleton

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Global generation across an extension when the connecting map vanishes. -/
theorem generated_middle {a : F.Hom H} {b : H.Hom G} (s : ModSh.ShortExact a b)
    (hf : F.Generated) (hg : G.Generated) (hv : Subsingleton (F.H 1)) : H.Generated := by
  have sur : Surjective (b.H 0) := Cx.surj_of_exact_zero (s.les.right rfl) hv
  intro p _
  let W := Submodule.span (𝓐 p) {z | ∃ t, H.RegOn Set.univ t ∧ t p = z}
  have hker : LinearMap.ker (b p) ≤ W := by
    rw [LinearMap.exact_iff.mp (s.exact p), ← Submodule.map_top, ← hf p trivial,
      Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact Submodule.subset_span ⟨a.rawMap t,a.regOn ht,rfl⟩
  have hmap : W.map (b p) = ⊤ := by
    refine top_unique ((hg p trivial).ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨t,ht,rfl⟩
    let r := Sheets.mkGlobal G.sheets t (Sheets.global_of_regAt fun x ↦ ht (Set.mem_univ x))
    obtain ⟨z,hz⟩ := sur (G.hZero r)
    obtain ⟨q,rfl⟩ := H.hZero.surjective z
    have e : b.sections q = r := G.hZero.injective (by rwa [← b.H_hZero])
    exact ⟨q p (),Submodule.subset_span ⟨_,fun x _ ↦ q.isGlobal.regAt x,rfl⟩,
      congrArg (fun w ↦ w p ()) e⟩
  change W = ⊤
  rw [← sup_eq_left.mpr hker,← Submodule.comap_map_eq,hmap,Submodule.comap_top]

/-- A nonsplit analytic extension acquires a line presentation from the two
ends alone. In particular no vanishing for the middle term is assumed. -/
theorem extension_generated (A : Realization F) (B : Realization G)
    {a : F.Hom H} {b : H.Hom G} (s : ModSh.ShortExact a b) :
    ∃ L : HolLine Y.ratPt, (H.twist L).Generated := by
  obtain ⟨L,hf,hg,hv⟩ := common_twist A B
  have st : ModSh.ShortExact (a.twist L) (b.twist L) := ⟨s.inj,s.exact,s.surj⟩
  exact ⟨L,generated_middle st hf hg hv⟩

/-- A purely analytic construction principle. Starting with holomorphic
lines we may use arbitrary extensions, VB quotients and kernels of bundle
epimorphisms. The operations are on the actual analytic modules. -/
inductive Built : ModSh.{0,0,0} 𝓐 → Prop
  | line (L : HolLine Y.ratPt) : Built L.toMod
  | quotient {P Q : ModSh.{0,0,0} 𝓐} (b : P.Hom Q) (hb : ∀ p, Surjective (b p))
      (hQ : Q.VB) (hP : Built P) : Built Q
  | subbundle {P Q : ModSh.{0,0,0} 𝓐} (a : P.Hom Q) (ha : ∀ p, Injective (a p))
      (hP : P.VB) (hc : a.range.quotient.VB) (hQ : Built Q) : Built P
  | extension {P Q T : ModSh.{0,0,0} 𝓐} {a : P.Hom T} {b : T.Hom Q}
      (s : ModSh.ShortExact a b) (hT : T.VB) (hP : Built P) (hQ : Built Q) : Built T

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Restrict line generation to a subbundle. The ambient bundle need not
split, and the quotient need not have a model. -/
theorem span_subbundle (a : F.Hom G) (ha : ∀ p, Injective (a p))
    (hc : a.range.quotient.VB) (h : ∀ p, lineSpan G p = ⊤) : ∀ p, lineSpan F p = ⊤ := by
  have hk := kernel_lineSpan hc a.range.mkQ a.range.mkQ_surjective h
  rw [ModSh.Sub.ker_mkQ] at hk
  let b := a.codRestrict a.range (fun _ x ↦ ⟨x,rfl⟩)
  have hb (p : Y.ratPt) : Bijective (b p) := by
    refine ⟨fun x y e ↦ ha p (congrArg Subtype.val e),?_⟩
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  let e := ModSh.Equiv.ofBijective b hb
  exact lineSpan_quotient e.symm.toHom (fun p ↦ (e.symm p).surjective) hk

/-- Existence is proved recursively; the construction has no algebraic fields. -/
theorem Built.model (h : Built F) : Nonempty (Realization F) := by
  induction h with
  | line L => exact ⟨holLine L⟩
  | quotient b hb hQ _ ih =>
    obtain ⟨A⟩ := ih
    obtain ⟨P⟩ := (presentation_iff_lineSpan hQ).mpr
      (lineSpan_quotient b hb (analytic_span A.vb.fp A.bc))
    exact ⟨P.realize hQ⟩
  | subbundle a ha hP hc _ ih =>
    obtain ⟨A⟩ := ih
    obtain ⟨P⟩ := (presentation_iff_lineSpan hP).mpr
      (span_subbundle a ha hc (analytic_span A.vb.fp A.bc))
    exact ⟨P.realize hP⟩
  | extension s hT _ _ ih jh =>
    obtain ⟨A⟩ := ih
    obtain ⟨B⟩ := jh
    obtain ⟨_,hg⟩ := extension_generated A B s
    obtain ⟨P⟩ := presentation_of_generated hT hg
    exact ⟨P.realize hT⟩
end Extensions

open GradedFrame BlockRead

/-- Intrinsic test at a point on a map of analytic sheaves. It uses a single
nonzero maximal minor on the residue fibre and allows locally varying ranks. -/
def FibreMinor (a : F.Hom G) (p : Y.ratPt) : Prop :=
  ∃ (r d : ℕ) (c : Module.Basis (Fin r) (𝓐 p) (F p))
    (b : Module.Basis (Fin r ⊕ Fin d) (𝓐 p) (G p)),
    ((fibreEval p).mapMatrix (minor b (fun i ↦ a p (c i)))).det ≠ 0

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Both the embedding and local freeness of the literal quotient are
consequences of the residue test. There is no global splitting hypothesis. -/
theorem FibreMinor.spec {a : F.Hom G} {p : Y.ratPt} (h : FibreMinor a p)
    (hf : F.FTAt p) (hg : G.FPAt p) :
    Injective (a p) ∧ (grade a).VBAt p ∧ F.VBAt p ∧ G.VBAt p := by
  obtain ⟨r,d,c,b,hn⟩ := h
  obtain ⟨A,hp,_⟩ := exists_of_minor a hf hg c b hn
  have up : F.FreeOn A.U (Fin r) := ModSh.freeOn_iff_basis.mpr ⟨A.u,A.ru,A.upper⟩
  have lo : G.FreeOn A.U (Fin r ⊕ Fin d) := by
    refine ModSh.freeOn_iff_basis.mpr
      ⟨Sum.elim (fun i ↦ a.rawMap (A.u i)) A.v,?_,fun y hy ↦ ?_⟩
    · rintro (i|j)
      · exact a.regOn (A.ru i)
      · exact A.rv j
    · obtain ⟨e,he,he'⟩ := A.lower y hy
      exact ⟨e,Sum.rec he he'⟩
  have vu : F.FreeAt p (Fin r) := ⟨A.U,A.op.mem_nhds hp,up⟩
  have vl : G.FreeAt p (Fin r ⊕ Fin d) := ⟨A.U,A.op.mem_nhds hp,lo⟩
  refine ⟨?_,(A.freeAt hp).vbAt,vu.vbAt,vl.vbAt⟩
  obtain ⟨c',hc⟩ := A.upper p hp
  obtain ⟨b',hb,_⟩ := A.lower p hp
  let g := b'.constr (𝓐 p) (Sum.elim (fun i ↦ c' i) (fun _ ↦ 0))
  have e : g.comp (a p) = LinearMap.id := by
    apply c'.ext
    intro i
    rw [LinearMap.comp_apply,hc,← hb]
    simp only [g, Module.Basis.constr_basis, Sum.elim_inl, LinearMap.id_apply, hc]
  exact (show LeftInverse g (a p) from fun x ↦ LinearMap.congr_fun e x).injective

omit [IsProjective Y.π] [Smooth Y.π] in
/-- An adapted analytic frame exhibits the required minor: the matrix is
literally the identity in this basis, including the rank zero case. -/
theorem FibreMinor.of_frame {a : F.Hom G} {r d : ℕ} {p : Y.ratPt}
    (A : GradedFrame.Frame a r d) (hp : p ∈ A.U) : FibreMinor a p := by
  exact ⟨r,d,A.exists_minor hp⟩

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Index changes in an actual subquotient need no chosen comparison maps. -/
theorem subquotient_congr {P Q P' Q' : F.Sub} (a : P ≤ Q) (b : P' ≤ Q')
    (e : P = P') (f : Q = Q') : subquotient a = subquotient b := by
  subst P' Q'
  rfl

section Incidence
open Positive.Active.Higgs.Plucker.GeneralSNC.Descent
variable {D : Set Y.X} {k r : ℕ} (S : System D k) (i : Y.ratPt)
  {P : Y.ratPt → Submodule ℂ (Cn k)} {L : Cn k →ₗ[ℂ] Cn r}
  {v : Fin r → Y.ratPt → Cn k} {x : Y.ratPt}

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Normalized columns also split the inclusion in the *whole* lattice
locally. In particular the cokernel needed for `span_subbundle` is free. -/
theorem quotient_freeAt_of_normal (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val) :
    (grade (S.prolong P).subtype).FreeAt x (Fin (k-r)) := by
  obtain ⟨s, _, hs⟩ := S.bases_of_normal P i hi hv hn
  obtain ⟨he, c, hc⟩ := hs.self_of_nhds
  have eq (b : Fin r) : (c b).val = S.liftVec i (v b) x := by rw [hc, he]
  have li : LinearIndependent ℂ (fun b ↦ chartEval S i x (c b).val) := by
    simp_rw [eq, fun b ↦ chartEval_lift S i (hv b)]
    exact independent_of_normal S i hv hn
  have hr : r ≤ k := by simpa [Cn] using li.fintype_card_le_finrank
  have hk := (S.vbOfRank x).reindex (finCongr (show k = r + (k-r) by omega))
  obtain ⟨A,hx,_⟩ := exists_of_fibre (S.prolong P).subtype
    (S.freeAt_of_normal P i hi hv hn).vbAt.ftAt hk c c.span_eq (chartEval S i x) li
  exact A.freeAt hx

omit [IsProjective Y.π] [Smooth Y.π] in
theorem rank_locally_constant {ρ : Y.ratPt → ℕ} (hf : ∀ x, F.FreeAt x (Fin (ρ x))) :
    IsLocallyConstant ρ := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(hf x).eventually] with y hy
  obtain ⟨b⟩ := hy.exists_basis
  obtain ⟨c⟩ := (hf y).exists_basis
  simpa using (Module.finrank_eq_card_basis c).symm.trans (Module.finrank_eq_card_basis b)

omit [IsProjective Y.π] [Smooth Y.π] in
/-- The last line is recovered from one fibre on a connected analytic space,
not from a chosen line isomorphism, nor from a globally prescribed rank. -/
theorem line_of_one_fibre [PreconnectedSpace Y.ratPt] {ρ : Y.ratPt → ℕ}
    (hf : ∀ x, F.FreeAt x (Fin (ρ x))) (hr : ∃ x, ρ x = 1) :
    ∃ A : HolLine Y.ratPt, Nonempty (A.toMod.Equiv F) := by
  have hl := rank_locally_constant hf
  obtain ⟨p,hp⟩ := hr
  apply ModSh.exists_lineBundle_iff.mpr
  intro x
  apply (hf x).reindex
  exact Fintype.equivOfCardEq (by rw [Fintype.card_fin,hl.apply_eq_of_preconnectedSpace x p,
    hp,Fintype.card_unit])

omit [IsProjective Y.π] [Smooth Y.π] in
/-- Includes the case of a plateau (zero quotient). -/
theorem Built.of_small [PreconnectedSpace Y.ratPt] {ρ : Y.ratPt → ℕ}
    (hf : ∀ x, F.FreeAt x (Fin (ρ x))) (hr : ∃ x, ρ x ≤ 1) : Built F := by
  have hv : F.VB := fun y ↦ (hf y).vbAt
  obtain ⟨x,hx⟩ := hr
  by_cases hz : ρ x = 0
  · refine Built.quotient 0 (fun y z ↦ ?_) hv (Built.line 1)
    have hy : ρ y = 0 := ((rank_locally_constant hf).apply_eq_of_preconnectedSpace y x).trans hz
    obtain ⟨c⟩ := ((hf y).reindex (finCongr hy)).exists_basis
    exact ⟨0,c.repr.injective (Finsupp.ext fun i ↦ Fin.elim0 i)⟩
  · obtain ⟨A,⟨e⟩⟩ := line_of_one_fibre hf ⟨x,by omega⟩
    exact Built.quotient e.toHom (fun y ↦ (e y).surjective) hv (Built.line A)
end Incidence

end VBAlgebraize

open VBAlgebraize GradedFrame
variable {Y : SchFT ℂ} {l : ℕ} {D : Set Y.X}
local notation "φ" => Y.π.anHolMap cxPt
local notation "𝓐" => HolSheaf Y.ratPt

/-- A descending holomorphic filtration with a marked last line. Only the
ambient sheaf needs local finite presentation. Subsequent steps need just
local finite type; no generators by global sections occur here. -/
structure AnalyticFlag (Y : SchFT ℂ) (l : ℕ) where
  step : Fin (l+2) → ModSh.{0,0,0} (HolSheaf Y.ratPt)
  inc : ∀ i : Fin (l+1), (step i.succ).Hom (step i.castSucc)
  ambientFP : (step 0).FP
  finite : ∀ i : Fin (l+1), (step i.succ).FT
  minor : ∀ i p, FibreMinor (inc i) p
  top : HolLine Y.ratPt
  identify : top.toMod.Equiv (step (Fin.last (l+1)))

namespace AnalyticFlag
variable (T : AnalyticFlag Y l)

/-- The actual successive quotients and the final step, not independent
modules of the expected ranks. -/
def block : Fin (l+2) → ModSh.{0,0,0} 𝓐 :=
  Fin.lastCases (motive := fun _ ↦ ModSh.{0,0,0} 𝓐)
    (T.step (Fin.last (l+1))) (fun i ↦ grade (T.inc i))

@[simp] theorem block_cast (i : Fin (l+1)) : T.block i.castSucc = grade (T.inc i) := by
  rw [block,Fin.lastCases_castSucc]

@[simp] theorem block_last : T.block (Fin.last (l+1)) = T.step (Fin.last (l+1)) := by
  rw [block,Fin.lastCases_last]

theorem step_fp (i : Fin (l+2)) : (T.step i).FP :=
  Fin.induction (motive := fun j ↦ (T.step j).FP) T.ambientFP
    (fun j ih p ↦ ((T.minor j p).spec (T.finite j p) (ih p)).2.2.1.fpAt) i

theorem injective (i : Fin (l+1)) (p : Y.ratPt) : Injective (T.inc i p) :=
  ((T.minor i p).spec (T.finite i p) (T.step_fp _ p)).1

theorem grade_vb (i : Fin (l+1)) : (grade (T.inc i)).VB :=
  fun p ↦ ((T.minor i p).spec (T.finite i p) (T.step_fp _ p)).2.1

theorem step_vb (i : Fin (l+2)) : (T.step i).VB := by
  refine Fin.cases (motive := fun j ↦ (T.step j).VB) ?_ (fun j p ↦ ?_) i
  · exact fun p ↦ ((T.minor 0 p).spec (T.finite 0 p) (T.step_fp _ p)).2.2.2
  · exact ((T.minor j p).spec (T.finite j p) (T.step_fp _ p)).2.2.1

/-- The ambient generation condition need only be checked once. -/
def Ambient : Prop := ∀ p, lineSpan (T.step 0) p = ⊤

theorem step_span (h : T.Ambient) (i : Fin (l+2)) : ∀ p, lineSpan (T.step i) p = ⊤ :=
  Fin.induction (motive := fun j ↦ ∀ p, lineSpan (T.step j) p = ⊤) h
    (fun j ih ↦ span_subbundle (T.inc j) (T.injective j) (T.grade_vb j) ih) i

theorem block_vb (i : Fin (l+1)) : (T.block i.castSucc).VB := by
  rw [block_cast]
  exact T.grade_vb i

theorem block_span (h : T.Ambient) (i : Fin (l+1)) :
    ∀ p, lineSpan (T.block i.castSucc) p = ⊤ := by
  rw [block_cast]
  exact lineSpan_quotient (T.inc i).range.mkQ (T.inc i).range.mkQ_surjective
    (T.step_span h i.castSucc)

/-- These are local analytic maps on the genuine subquotients. -/
abbrev Arrows (D : Set Y.X) := ∀ i : Fin (l+1), LocalArrow (T.block i.succ)
  ((T.block i.castSucc).tensor ((φ).pullMod (logCotangent Y.π D)))

/-- No global presentation, algebraic bundle, or descended arrow in the input. -/
def grading [IsProjective Y.π] (h : T.Ambient) (θ : T.Arrows D) : AnalyticGrading D l where
  P := T.block
  vb := T.block_vb
  pres := fun i ↦ (presentation_iff_lineSpan (T.block_vb i)).mpr (T.block_span h i)
  top := T.top
  identify := by rw [block_last]; exact T.identify
  θ := θ

/-- An alternative independent of any choice of ample bundle or H¹ bound. -/
theorem ambient_of_built [IsProjective Y.π] [Smooth Y.π] (h : Built (T.step 0)) : T.Ambient := by
  obtain ⟨A⟩ := h.model
  exact analytic_span A.vb.fp A.bc

/-- Non-split successive extensions suffice, including zero jumps. There is
no generation or cohomological assumption on the ambient bundle here. -/
theorem built_of_grades (h : ∀ i, Built (grade (T.inc i))) : Built (T.step 0) := by
  refine Fin.reverseInduction (motive := fun i ↦ Built (T.step i)) ?_ ?_ 0
  · exact Built.quotient T.identify.toHom (fun y ↦ (T.identify y).surjective) (T.step_vb _)
      (Built.line T.top)
  intro i ih
  have he : ModSh.ShortExact (T.inc i) (T.inc i).range.mkQ := by
    refine ⟨T.injective i,fun p ↦ ?_,(T.inc i).range.mkQ_surjective⟩
    rw [LinearMap.exact_iff,← ModSh.Hom.ker_stalk,ModSh.Sub.ker_mkQ,ModSh.Hom.range_stalk]
  exact Built.extension he (T.step_vb _) ih (h i)

/-- One pointwise interpolation bound on the ambient, not on any of the
successive quotients or on any relation sheaf. -/
theorem ambient_of_H1 (h : ∀ p, ∃ L : HolLine Y.ratPt,
    Subsingleton ((vanishAt ((T.step 0).twist L) p).mod.H 1)) : T.Ambient := by
  intro p
  obtain ⟨L,hL⟩ := h p
  exact lineSpan_of_H1 (T.step_vb 0) p L hL

/-- Certificates on a nested family. The inclusion and both submodules stay
as parameters, so the description of each quotient is preserved by descent. -/
structure Nested {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
    (P : Fin (l+2) → M.Sub) (a : ∀ i : Fin (l+1), P i.succ ≤ P i.castSucc) where
  fp : (P 0).mod.FP
  ft : ∀ i : Fin (l+1), (P i.succ).mod.FT
  minor : ∀ i x, FibreMinor (ModSh.Sub.inclusion (a i)) x
  top : HolLine Y.ratPt
  identify : top.toMod.Equiv (P (Fin.last (l+1))).mod

namespace Nested
variable {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {P : Fin (l+2) → M.Sub}
  {a : ∀ i : Fin (l+1), P i.succ ≤ P i.castSucc} (U : Nested P a)

def flag : AnalyticFlag Y l where
  step i := (P i).mod
  inc i := ModSh.Sub.inclusion (a i)
  ambientFP := U.fp
  finite := U.ft
  minor := U.minor
  top := U.top
  identify := U.identify

theorem ambient (h : ∀ p, lineSpan (P 0).mod p = ⊤) : U.flag.Ambient := h

theorem block (i : Fin (l+1)) : U.flag.block i.castSucc = subquotient (a i) :=
  U.flag.block_cast i

theorem ambient_of_small [IsProjective Y.π] [Smooth Y.π] [PreconnectedSpace Y.ratPt]
    (ρ : Fin (l+1) → Y.ratPt → ℕ)
    (hf : ∀ i x, (subquotient (a i)).FreeAt x (Fin (ρ i x)))
    (hs : ∀ i, ∃ x, ρ i x ≤ 1) : U.flag.Ambient :=
  U.flag.ambient_of_built (U.flag.built_of_grades fun i ↦ Built.of_small (hf i) (hs i))
end Nested

end AnalyticFlag
end Positive.Active.Deng.AlgebraicBlocks

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry.Volume
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.AlgebraicBlocks Deng.AlgebraicBlocks.VBAlgebraize
  Deng.AlgebraicBlocks.FinitePresent Deng.GradedFrame
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
  SheetModel.proj WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm
  SelectedFrame.Restriction.top
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 650000
set_option maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} (X : F.SectionModel (l+1))
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} (h : PureFrameGrading.Compatible b G F.A F.q) {n : ℕ}
local notation "Z₁" => X.T.B.Z
local notation "D₁" => X.T.B.boundary.divisor
local notation "K₁" => logCotangent X.T.B.Z.π D₁
local notation "φ₁" => X.T.B.Z.π.anHolMap cxPt

section FromFlag
variable (T : AnalyticFlag X.T.B.Z l) (ha : T.Ambient) (θ : T.Arrows X.T.B.boundary.divisor)
  (hm : LowerFrames X.T.B.boundary.divisor (X.r.griffithsLine h X.T.B ^ n)
    (X.r.resolvedWeight h X.W X.T.B ^ n) T.top)

/-- Descend this analytic filtration on the chosen sheet. Only the lower
metric estimate on the actual top line enters the marking. -/
def flagBlocks (ha : T.Ambient) (θ : T.Arrows D₁)
    (hm : LowerFrames D₁ (X.r.griffithsLine h X.T.B ^ n)
      (X.r.resolvedWeight h X.W X.T.B ^ n) T.top) :
    Σ A : X.MarkedGrading h n, X.BlockComparison h (T.grading ha θ) A :=
  X.algebraicBlocks h (T.grading ha θ) hm

local notation "B₁" => X.flagBlocks h T ha θ hm

/-- For *any* comparison, the marked arrow is uniquely characterized
by the input on all charts, including stalks over the divisor. -/
theorem BlockComparison.eq_iff_on_chart {U : AnalyticGrading (Y := Z₁) D₁ l}
    {A : X.MarkedGrading h n} (c : X.BlockComparison h U A) (i : Fin (l+1))
    (j : (A.Q i.succ).Hom ((A.Q i.castSucc).tensor K₁)) :
    j = A.θ i ↔ ∀ k p, p ∈ (U.θ i).U k → ∀ x : A.Q i.succ p.val.support,
      (U.θ i).map k p (c.u i.succ p x) =
        ((c.u i.castSucc).tensor ((φ₁).unitMod K₁)) p (j p.val.support x) := by
  have hb := vb_of_split A.vb A.e
  have hu := descend_charts (hb i.succ).fp (hb i.castSucc).fp (c.bc i.succ)
    (c.bc i.castSucc) (U.vb i) (sncn_of_dim X.T.B.active_snc).logCot.vb (U.θ i)
  constructor
  · rintro rfl
    exact c.on_chart X h i
  · exact fun hj ↦ hu.unique hj (c.on_chart X h i)

/-- Entry point to the terminal test. Neither `BlockDet` nor a family of
algebraic models is a hypothesis. The separate metric test remains explicit. -/
theorem target_of_flag (hn : 0 < n) (hu : UpperPower h X.W n X.D)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : Model V) (ht : (B₁).1.LocalTest hu (B₁).2 M) : Whole.HypothesisCut.OpenTarget X.T.A := by
  apply MarkedGrading.target_of_analytic (X := X) (h := h)
  exact ⟨n,hn,hu,T.grading ha θ,hm,V,inferInstance,inferInstance,inferInstance,M,ht⟩
end FromFlag

section Weight
local notation "𝒮" => X.r.generalSystem h X.T.B
local notation "𝒲" => X.r.generalWeightBundle h X.T.B
local notation "𝒫₁" => X.r.generalFlag h X.T.B
local notation "𝒞" => X.r.generalChart h X.T.B
local notation "k₀" => Module.finrank ℂ (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀)

/-- Test only proper, positive ranks over the complement of the open sheet,
and only in the chosen consecutive window. -/
def WeightBounds (j : ℤ) : Prop :=
  ∀ (i : Fin (l+2)) (x : (Z₁).ratPt), x.val.support ∈ (Set.range X.T.B.w.hom)ᶜ →
    0 < (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) → (𝒞 x).m.rankAtCenter (j + (i.val : ℤ)) < k₀ →
      (𝒞 x).RankBound (j + (i.val : ℤ))

/-- A check at any one centre, not a choice of the extended top line. -/
def WeightTop (j : ℤ) : Prop :=
  ∃ x : (Z₁).ratPt, (𝒞 x).m.rankAtCenter (j + ((Fin.last (l+1)).val : ℤ)) = 1

variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)

include hb in
theorem weight_bound (i : Fin (l+2)) (x : (Z₁).ratPt) : (𝒞 x).RankBound (j + (i.val : ℤ)) := by
  by_cases hx : x.val.support ∈ (Set.range X.T.B.w.hom)ᶜ
  · exact (𝒞 x).rankBound_of_proper _ (hb i x hx)
  · exact (𝒞 x).rankBound_off _ hx

include hb in
theorem weight_free (i : Fin (l+2)) (x : (Z₁).ratPt) :
    ((𝒫₁) (j + (i.val : ℤ))).mod.FreeAt x (Fin ((𝒞 x).m.rankAtCenter (j + (i.val : ℤ)))) :=
  X.r.generalFlag_freeAt h X.T.B _ x (X.weight_bound h j hb i x)

theorem weight_le (i : Fin (l+1)) : (𝒫₁) (j + (i.succ.val : ℤ)) ≤ (𝒫₁) (j + (i.castSucc.val : ℤ)) :=
  X.r.generalFlag_antitone h X.T.B (add_le_add_right (Nat.cast_le.mpr (Nat.le_succ i.val)) j)

/-- The reference jump is a numerical test in the original chart. -/
def weightJump (i : Fin (l+1)) (x : (Z₁).ratPt) : ℕ :=
  (𝒞 x).m.rankAtCenter (j + (i.castSucc.val : ℤ)) - (𝒞 x).m.rankAtCenter (j + (i.succ.val : ℤ))

include hb in
theorem weight_minor_free (i : Fin (l+1)) (x : (Z₁).ratPt) :
    FibreMinor (ModSh.Sub.inclusion (X.weight_le h j i)) x ∧
      (subquotient (X.weight_le h j i)).FreeAt x (Fin (X.weightJump h j i x)) := by
  obtain ⟨_,v,hv,_,_,hn⟩ := X.r.generalFlag_normal h X.T.B _ x (X.weight_bound h j hb i.succ x)
  obtain ⟨A,hx,_⟩ := GradedFrame.exists_of_normal (𝒮) x
    (P := X.r.generalFibreStep h X.T.B (j + (i.succ.val : ℤ))) (Q := (𝒫₁) (j + (i.castSucc.val : ℤ)))
    (X.weight_le h j i) ((𝒮).center x) hv hn (X.weight_free h j hb i.castSucc x)
  exact ⟨FibreMinor.of_frame A hx,A.freeAt hx⟩

include hb ht in
theorem weight_line : ∃ A : HolLine (Z₁).ratPt,
    Nonempty (A.toMod.Equiv ((𝒫₁) (j + ((Fin.last (l+1)).val : ℤ))).mod) := by
  have := ret_ratPt_connected (Z₁)
  exact line_of_one_fibre (X.weight_free h j hb (Fin.last _)) ht

/-- The actual incidence filtration on the zero-weight extension. No input
of submodules, finite presentations, quotient frames or top identification. -/
def weightData (hb : X.WeightBounds h j) (ht : X.WeightTop h j) :
    AnalyticFlag.Nested (fun i : Fin (l+2) ↦ (𝒫₁) (j + (i.val : ℤ))) (X.weight_le h j) where
  fp x := (X.weight_free h j hb 0 x).vbAt.fpAt
  ft i x := (X.weight_free h j hb i.succ x).vbAt.ftAt
  minor i x := (X.weight_minor_free h j hb i x).1
  top := (X.weight_line h j hb ht).choose
  identify := Classical.choice (X.weight_line h j hb ht).choose_spec

def weightFlag (hb : X.WeightBounds h j) (ht : X.WeightTop h j) : AnalyticFlag Z₁ l :=
  (X.weightData h j hb ht).flag

include hb in
/-- One generation test on the whole zero-weight bundle suffices, even if
the first index in the window is not the bottom index of the filtration. -/
theorem weight_span (hg : ∀ p, lineSpan (𝒲) p = ⊤) (i : Fin (l+2)) :
    ∀ p, lineSpan ((𝒫₁) (j + (i.val : ℤ))).mod p = ⊤ := by
  let P := (𝒫₁) (j + (i.val : ℤ))
  refine span_subbundle P.subtype P.subtype_injective (fun x ↦ ?_) hg
  obtain ⟨_,v,hv,_,_,hn⟩ := X.r.generalFlag_normal h X.T.B _ x (X.weight_bound h j hb i x)
  exact (quotient_freeAt_of_normal (𝒮) x (P := X.r.generalFibreStep h X.T.B (j + (i.val : ℤ)))
    ((𝒮).center x) hv hn).vbAt

local notation "T₀" => X.weightFlag h j hb ht

theorem weight_ambient (hg : ∀ p, lineSpan (𝒲) p = ⊤) : (T₀).Ambient :=
  (X.weightData h j hb ht).ambient (X.weight_span h j hb hg 0)

/-- The nonfinal blocks are the actual adjacent incidence quotients. -/
theorem weight_block (i : Fin (l+1)) :
    (T₀).block i.castSucc = X.r.generalGrade h X.T.B (j + (i.val : ℤ)) := by
  have eq : j + (i.succ.val : ℤ) = j + (i.val : ℤ) + 1 := by
    rw [Fin.val_succ,Nat.cast_succ,add_assoc]
  have e := subquotient_congr (X.weight_le h j i) (X.r.generalFlag_succ h X.T.B (j + (i.val : ℤ)))
    (congrArg (𝒫₁) eq) rfl
  exact ((X.weightData h j hb ht).block i).trans e

/-- No generation assumption at all for successive line or zero quotients.
The numerical jump test can use a different centre for each index. -/
theorem weight_ambient_of_small (hs : ∀ i, ∃ x, X.weightJump h j i x ≤ 1) : (T₀).Ambient := by
  have := ret_ratPt_connected (Z₁)
  exact (X.weightData h j hb ht).ambient_of_small (X.weightJump h j)
    (fun i x ↦ (X.weight_minor_free h j hb i x).2) hs

/-- An alternative with arbitrary jumps: point interpolation on the single
zero-weight bundle. The twisting line need not be uniform in the point. -/
theorem weight_ambient_of_H1 (hv : ∀ p, ∃ A : HolLine (Z₁).ratPt,
    Subsingleton ((vanishAt ((𝒲).twist A) p).mod.H 1)) : (T₀).Ambient := by
  apply X.weight_ambient h j hb ht
  intro p
  obtain ⟨A,hA⟩ := hv p
  exact lineSpan_of_H1 (X.r.generalWeightBundle_vb h X.T.B) p A hA

/-- From the chart tests to the algebraic chain and comparison, keeping the
prescribed local arrows on the true quotients. The last line is constructed. -/
def weightBlocks (ha : (T₀).Ambient) (θ : (T₀).Arrows D₁)
    (hm : LowerFrames D₁ (X.r.griffithsLine h X.T.B ^ n)
      (X.r.resolvedWeight h X.W X.T.B ^ n) (T₀).top) :
    Σ A : X.MarkedGrading h n, X.BlockComparison h ((T₀).grading ha θ) A :=
  X.flagBlocks h (T₀) ha θ hm

section Terminal
variable (ha : (X.weightFlag h j hb ht).Ambient)
  (θ : (X.weightFlag h j hb ht).Arrows X.T.B.boundary.divisor)
  (hm : LowerFrames X.T.B.boundary.divisor (X.r.griffithsLine h X.T.B ^ n)
    (X.r.resolvedWeight h X.W X.T.B ^ n) (X.weightFlag h j hb ht).top)
local notation "B₀" => X.weightBlocks h j hb ht ha θ hm

/-- Terminal criterion on the incidence filtration, with the metric test
performed on precisely the algebraization constructed from its local maps. -/
theorem target_of_weight (hn : 0 < n) (hu : UpperPower h X.W n X.D)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (M : Model V) (test : (B₀).1.LocalTest hu (B₀).2 M) : Whole.HypothesisCut.OpenTarget X.T.A :=
  X.target_of_flag h (T₀) ha θ hm hn hu M test
end Terminal
end Weight
end Positive.Active.SelectedFrame.SectionModel
end

open Positive.Active.Deng.AlgebraicBlocks Positive.Active.Deng.AlgebraicBlocks.VBAlgebraize
  Positive.Active.SelectedFrame.SectionModel
#print axioms analytic_span
#print axioms hom_bijective
#print axioms ofFP
#print axioms ofEquiv
#print axioms vb_iff
#print axioms descend_charts
#print axioms model_iff
#print axioms common_twist
#print axioms extension_generated
#print axioms Built.model
#print axioms FibreMinor.spec
#print axioms quotient_freeAt_of_normal
#print axioms line_of_one_fibre
#print axioms Built.of_small
#print axioms AnalyticFlag.grading
#print axioms AnalyticFlag.built_of_grades
#print axioms flagBlocks
#print axioms BlockComparison.eq_iff_on_chart
#print axioms target_of_flag
#print axioms weightFlag
#print axioms weight_block
#print axioms weight_ambient_of_small
#print axioms weight_ambient_of_H1
#print axioms weightBlocks
#print axioms target_of_weight
