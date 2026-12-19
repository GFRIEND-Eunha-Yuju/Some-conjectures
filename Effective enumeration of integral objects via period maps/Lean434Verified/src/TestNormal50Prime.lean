import TestNormal50Linear
import TestKltGeometry44Cohom
import SixKltLocalFixed

/-! # Actual finite quotients of resolution groups, not integral markings

The prime is taken in the *restricted finite quotient*. No order of the
possibly infinite germ image is used. The cyclic summand and the descent
through relative normalization adapt `SixKltGerm.prime_detector` and
`prime_obstruction`; we keep their common fixed point to apply the stronger
moving-point criteria of `SixKltPrime` to that very branch. -/
noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open Q478.Res Q478.Res.Glue Q478.Cover Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic
open OAI.NumberTheory.Vojta.Geometry Positive.PathGeneration.AtlasReduction
open scoped Classical ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000

namespace Positive.TheoremSix.Isolated.Normal50
open KltTopology KltGerm KltPrime KltFixed KltLocalFixed
open private cycle_on_power connected_summand normalization_generic same_branch
  lift_normalization ramified_fixed from SixKltGerm
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Finite
variable {Y : Type} [TopologicalSpace Y]

/-- Only the restriction to the fibre counts, not the order of the ambient quotient. -/
def restricted {S : Set Y} (a : S) (q : FiniteImage (FundamentalGroup Y a.val)) :=
  q.map.comp (FundamentalGroup.map (⟨Subtype.val,continuous_subtype_val⟩ : C(S,Y)) a)

theorem prime_factor {S : Set Y} (a : S) (q : FiniteImage (FundamentalGroup Y a.val))
    (γ : FundamentalGroup S a) (h : restricted a q γ ≠ 1) :
    ∃ n : ℕ, n.Prime ∧ n ∣ Nat.card (restricted a q).range := by
  apply Nat.exists_prime_and_dvd
  intro he
  obtain ⟨c,hc⟩ := Nat.card_eq_one_iff_exists.mp he
  exact h (congrArg Subtype.val ((hc ((restricted a q).rangeRestrict γ)).trans (hc 1).symm))
end Finite

/-- A connected finite étale scheme carrying a free symmetry, joined to
itself over the prescribed subspace. No claim of surjectivity on components
of the ambient scheme disjoint from the chosen point. -/
theorem cyclic_of_factor {Y : SchFT ℂ} [Smooth Y.π] (S : Set Y.ratPt) (a : S)
    (q : FiniteImage (FundamentalGroup Y.ratPt a.val))
    (n : ℕ) (hn : n.Prime) (hd : n ∣ Nat.card (restricted a q).range) :
    ∃ (A : SchFT ℂ) (e : A ⟶ Y) (δ : End A.X) (z w : ↥(e.pt ⁻¹' S)),
      IsFinite e.hom ∧ Etale e.hom ∧ ConnectedSpace A.X ∧ δ ≫ e.hom = e.hom ∧
      orderOf δ = n ∧ (∀ y : A.ratPt, δ.pt y.val ≠ y.val) ∧ Joined z w ∧
      δ.pt z.val.val = w.val.val := by
  let j : C(S,Y.ratPt) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨A,e,hf,he,_,⟨B⟩,_⟩ := smooth_regular_cover (O := Y) (o := a.val) (MonoidHom.id _) q
  let φ := restricted a q
  let := Fintype.ofFinite φ.range
  let : Fact n.Prime := ⟨hn⟩
  have div : n ∣ Fintype.card φ.range := by rw [← Nat.card_eq_fintype_card]; exact hd
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card n div
  obtain ⟨pow,ne⟩ := orderOf_eq_prime_iff.mp hg
  obtain ⟨γ,eq⟩ := g.property
  have follow (k) : e.finCovering_pt.covering.monodromy (γ.toPath.map j) (B.coord k) =
      B.coord (g.val * k) := by
    rw [← eq]; exact B.follow (FundamentalGroup.map j a γ) k
  obtain ⟨T,r,d,z,hfr,her,dr,dn,nz,w,join,dz⟩ := cycle_on_power e S a B.coord γ g.val
    (fun en ↦ ne (Subtype.ext en)) n (congrArg (fun t : φ.range ↦ t.val) pow) follow
  obtain ⟨C,t,δ,u,v,ht,het,hc',δt,δn,free,path,δu⟩ := connected_summand r S d n z w dr dn nz join dz
  refine ⟨C,t,δ,u,v,ht,het,hc',δt,orderOf_eq_prime_iff.mpr ⟨δn,?_⟩,free,path,δu⟩
  intro eq
  apply free u.val
  rw [eq,End.one_def]
  exact Scheme.pt.ext (Category.comp_id _)

/-- A smooth modification over a *specified* branch with a connected
reduced SNC fibre and a positive coherent cohomology rank prime to `n`
(for `n` prime). Neither a Hodge comparison nor vanishing is assumed. -/
def ExcessAt {T : Scheme.{0}} (ρ : T ⟶ Sp ℂ) (t : T.pt ℂ) (n : ℕ) : Prop :=
  ∃ (B : Scheme.{0}) (v : B ⟶ T),
    let F := pullback v t.hom
    let f := ι F ≫ pullback.snd v t.hom
    letI := (red F).𝒪.self.scalar f.spSections
    IsProjective v ∧ Birat v ∧ Smooth (v ≫ ρ) ∧ ConnectedSpace ↥(red F) ∧
    (∃ (L : Type) (_ : Finite L) (V : L → B.IdealSheafData), (v ≫ ρ).SNC V ∧
      (∀ k, IsIrreducible ((V k).support : Set B)) ∧
      ∀ y : B, v y = t.support ↔ ∃ k, y ∈ (V k).support) ∧
    Module.finrank ℂ ((red F).𝒪.self.H 0) = 1 ∧
    ∃ k : ℕ, 0 < k ∧ Nontrivial ((red F).𝒪.self.H k) ∧
      ¬ n ∣ Module.finrank ℂ ((red F).𝒪.self.H k)

section Base
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} {i : I ⟶ X} [IsOpenImmersion i]
    {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}

/-- A single bad branch, with the action, ramification, singularity and
numerical lower bounds on the local scheme fibre all witnessed together.
The map on this stalk is nonflat if the original base is normal. -/
def LargePrime (i : I ⟶ X) (π : X ⟶ Sp ℂ) (x : π.An s₀) (n : ℕ) : Prop :=
  ∃ (N : Scheme.{0}) (r : N ⟶ X) (D : End N) (t : r.An x.val),
    AlgebraicGeometry.IsIntegral N ∧ nnNormal N ∧ IsFinite r ∧ Etale (pullback.snd r i) ∧
    D ≫ r = r ∧ orderOf D = n ∧
    (∀ y : (r ≫ π).An s₀, (r.pt y.val).support ∈ range i → D.pt y.val ≠ y.val) ∧
    D.pt t.val = t.val ∧ ¬ _root_.IsReduced (BranchRing r t.val.support) ∧
    ¬ InvariantTrait i r D t.val ∧ ¬ IsRegularLocalRing (N.Os t.val.support) ∧
    1 < fibreEDim (r.mapOs t.val.support) ∧
    2 < Module.length (BranchRing r t.val.support) (BranchRing r t.val.support) ∧
    ¬ QuotientChart (r.mapOs t.val.support) ∧ ¬ LocalDouble (N.Os t.val.support) ∧
    (nnNormal X → ¬ (r.mapOs t.val.support).Flat) ∧
    (nnNormal X → ∀ y : N, Order.coheight (r y) = Order.coheight y ∧
      (Order.coheight y ≤ 1 → r.EtaleAt y)) ∧
    ExcessAt (r ≫ π) t.val n

omit [IsOpenImmersion i] in
theorem LargePrime.obstruction {x : π.An s₀} {n : ℕ} (h : LargePrime i π x n) :
    PrimeObstruction i π x n := by
  obtain ⟨N,r,D,t,hi,hn,hf,he,hb,ho,ha,ht,hz,hv,_⟩ := h
  exact ⟨N,r,D,t,hi,hn,hf,he,hb,ho,ha,ht,hz,hv⟩

/-- This direction is independent of any period input. Every prime factor
of any actual finite image of the exceptional loops forces a thick, singular
branch in a finite normal cover of the original base. -/
theorem large_of_factor [LocallyOfFiniteType π] (hp : P.Resolves i π p) (hd : DenseRange i)
    (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x}))
    (q : FiniteImage (FundamentalGroup (P.π.An s₀) a.val))
    (n : ℕ) (hn : n.Prime) (div : n ∣ Nat.card (restricted a q).range) :
    LargePrime i π x n := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let Y : SchFT ℂ := ⟨P.Y,P.π⟩
  let S := p.an hp.over ⁻¹' {x}
  obtain ⟨A,e,d,z,w,hf,he,hconn,de,dord,free,path,dz⟩ := cyclic_of_factor (Y := Y) S a q n hn div
  let g := e.hom ≫ p
  have ge : g ≫ π = A.π := by unfold g; rw [Category.assoc,hp.over]; exact e.over
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : AlgebraicGeometry.IsIntegral A.X := (g ≫ π).isIntegral_of_smooth
  have norm := normal_of_proper_smooth π g
  have : IrreducibleSpace g.normalization := g.toNormalization.surjective.irreducibleSpace
    g.toNormalization.continuous
  have (y : g.normalization) : _root_.IsReduced (g.normalization.presheaf.stalk y) := by
    have : IsDomain (g.normalization.presheaf.stalk y) := (norm y).1
    infer_instance
  have := isReduced_of_isReduced_stalk g.normalization
  have integ := isIntegral_of_irreducibleSpace_of_isReduced g.normalization
  have fin : IsFinite g.fromNormalization := Positive.Whole.nf_fromNormalization g π
  let r := g.fromNormalization
  let u := g.toNormalization
  have sq := (IsPullback.of_hasPullback e.hom P.j).paste_vert hp.isPullback
  have : IsFinite (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have : Etale (pullback.snd g i) := by unfold g; rw [← sq.isoPullback_inv_snd]; infer_instance
  have et : Etale (pullback.snd r i) := by
    unfold r
    rwa [← MorphismProperty.cancel_left_of_respectsIso (P := @Etale) (g.normalizationPullback i),
      g.normalizationPullback_snd, ← MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
        (pullback.snd g i).toNormalization, Scheme.Hom.toNormalization_fromNormalization]
  let : Fact n.Prime := ⟨hn⟩
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n
    (orderOf_eq_prime_iff.mp dord).1
  have fixed (y : A.ratPt) : D.pt (u.pt y.val) = u.pt (d.pt y.val) := by
    rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp]; exact congrArg (fun l ↦ Scheme.Hom.pt l y.val) comm
  have away (y : A.ratPt) (hy : (g.pt y.val).support ∈ range i) : D.pt (u.pt y.val) ≠ u.pt y.val := by
    intro eq
    apply free y
    apply Eq.symm
    exact normalization_generic hp e.hom hy (eq.symm.trans (fixed y))
  have ord : orderOf D = n := by
    refine orderOf_eq_prime_iff.mpr ⟨pow,?_⟩
    intro idD
    have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
    obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
      ((e.hom.isOpenMap_an (s := s₀) e.over).image_mem_nhds (univ_mem (α := A.ratPt) (f := 𝓝 z.val)))
    apply away y hy
    rw [idD,End.one_def]; exact Scheme.pt.ext (Category.comp_id _)
  have fibre (y : ↥(e.pt ⁻¹' S)) : (u ≫ r).pt y.val.val = x.val := by
    change (g.toNormalization ≫ g.fromNormalization).pt _ = _
    rw [g.toNormalization_fromNormalization]
    exact congrArg Subtype.val (show p.an hp.over (e.pt y.val) = x from y.property)
  have eq := same_branch x u r (fun y : ↥(e.pt ⁻¹' S) ↦ y.val.val)
    (continuous_subtype_val.comp continuous_subtype_val) fibre path
  let t : r.An x.val := ⟨u.pt z.val.val,fibre z⟩
  have fixed_t : D.pt t.val = t.val := by
    change D.pt (u.pt z.val.val) = _
    rw [fixed,dz]; exact eq.symm
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  have above (b : A.X.pt ℂ) (hb : u.pt b = t.val) : d.pt b ≠ b := by
    have bg : g.pt b = x.val := by
      rw [← g.toNormalization_fromNormalization,Scheme.pt.pt_comp,hb]; exact t.property
    exact free ⟨b,by rw [← ge,Scheme.pt.pt_comp,bg]; exact x.property⟩
  have large : 1 < fibreEDim (r.mapOs t.val.support) := by
    by_contra! h
    obtain ⟨b,hb,db⟩ := fixed_of_small_fibre hp hd e.hom d D comm base hn pow t.val ht fixed_t h
    exact above b hb db
  have no : ¬ InvariantTrait i r D t.val := by
    intro trait
    obtain ⟨b,hb,fix⟩ := fixed_of_trait g d D comm base t.val trait
    exact above b hb fix
  refine ⟨g.normalization,r,D,t,integ,norm,fin,et,base,ord,?_,fixed_t,?_,no,?_,large,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    obtain ⟨b,hb⟩ := lift_normalization g (r.pt y.val) ⟨y.val,rfl⟩
    let c : A.ratPt := ⟨b.val,by rw [← ge,Scheme.pt.pt_comp,b.property]; exact y.property⟩
    have hc : u.pt c.val = y.val := hb
    rw [← hc]
    exact away c (by change (g.pt b.val).support ∈ _; rw [b.property]; exact hy)
  · have ez : e.hom.pt z.val.val = e.hom.pt w.val.val := by
      rw [← dz,← Scheme.pt.pt_comp,de]
    let b (y : A.ratPt) : (e.hom ≫ P.π).An s₀ := ⟨y.val,by rw [e.over]; exact y.property⟩
    exact ramified_fixed hp hd e.hom (b z.val) (b w.val)
      (fun hzw ↦ free z.val (dz.trans hzw.symm)) ez eq
  · intro reg
    obtain ⟨b,hb,db⟩ := fixed_of_regular_generalization hp hd e.hom d D comm base hn pow t.val ht
      t.val fixed_t (specializes_refl _) reg
    exact above b hb db
  · exact lt_of_not_ge fun short ↦ large.not_ge (fibreEDim_le_one_of_length_le_two _ short)
  · exact fun chart ↦ no (invariantTrait_of_normalization hp hd e.hom x D t base fixed_t hn pow chart)
  · exact fun chart ↦ no (trait_on_normalization hp hd e.hom x D t base fixed_t hn pow chart)
  · intro normal
    have ne : d ≠ 1 := fun he ↦ hn.ne_one (dord.symm.trans (by rw [he,orderOf_one]))
    exact KltDescent.branch_nonflat_of_collision hp hd normal e.hom d de ne z.val.val
      ((fixed z.val).symm.trans fixed_t)
  · intro normal y
    exact ⟨KltDescent.detector_coheight hp normal e.hom y,
      (KltDescent.detector_quasiEtale hp hd normal e.hom).2.2.2 y⟩
  · let a' : g.An x.val := ⟨z.val.val,by
      rw [← g.toNormalization_fromNormalization]; exact fibre z⟩
    have hit : u.pt (d.pt a'.val) = u.pt a'.val := (fixed z.val).symm.trans fixed_t
    obtain ⟨B,m,_,_,info⟩ := KltDescent.collision_snc_higher hp e.hom d de n hn dord x a' hit
    exact ⟨B,m ≫ u,info⟩
end Base
end Positive.TheoremSix.Isolated.Normal50
end
