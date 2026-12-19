import RegularModel
import HiggsDiscTest

/-! # Transverse tests on one actual sheet in §4.3

A meridian on the open stratum of an irreducible boundary component is
independent of the point up to conjugacy. Finite original image off a
closed set controls the image of the selected divisor. The disc test
controls the opposite inclusion, needed for the logarithmic Jacobian.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Filter Topology Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Scheme.IdealSheafData
open scoped ENat
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection Resolved LogPullback

namespace SheetTest
variable {A Z O Y : SchFT ℂ} {w : A ⟶ Z} {n : ℕ}
    {J : Fin n → Z.X.IdealSheafData} {i : Fin n}

private def oneAxis {x : Z.X} (hi : x ∈ (J i).support)
    (ho : ∀ k, k ≠ i → x ∉ (J k).support) : Fin 1 ≃ Scheme.Hom.active x J :=
  Equiv.ofBijective (fun _ => ⟨i,hi⟩)
    ⟨fun _ _ _ => Subsingleton.elim _ _,fun k => ⟨0,Subtype.ext (by
      exact (not_ne_iff.mp fun h => ho k.val h k.property).symm)⟩⟩

/-- The open stratum of one prime is analytically connected. The homotopy
is for genuine tori, with arbitrary choices of coordinates and radii. -/
theorem prime_tori_homotopic [IsOpenImmersion w.hom] (hs : Z.π.SNC J)
    (he : ∀ z, z ∈ (Set.range w.hom)ᶜ ↔ ∃ k, z ∈ (J k).support)
    (hi : IsIrreducible ((J i).support : Set Z.X)) {x y : Z.ratPt}
    (hx : x.val.support ∈ (J i).support) (hy : y.val.support ∈ (J i).support)
    (hx' : ∀ k, k ≠ i → x.val.support ∉ (J k).support)
    (hy' : ∀ k, k ≠ i → y.val.support ∉ (J k).support)
    {T T' : C(Fin 1 → Circle,A.ratPt)}
    (hT : IsNormalTorus w J x (fun _ => i) T)
    (hT' : IsNormalTorus w J y (fun _ => i) T') : T.Homotopic T' := by
  let W := Z.closedSub (J i)
  let f : W ⟶ Z := Z.closedImm (J i)
  have hf : Set.range f.hom = ((J i).support : Set Z.X) := range_subschemeι _
  have hW : IrreducibleSpace W.X := by
    apply f.hom.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff.mpr
    rw [← isIrreducible_iff_irreducibleSpace,hf]
    exact hi
  let V : Set Z.X := ⋂ k : {k // k ≠ i}, ((J k.val).support : Set Z.X)ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun k => (J k.val).support.isClosed.isOpen_compl
  let U : W.X.Opens := ⟨f.hom ⁻¹' V,hV.preimage f.hom.continuous⟩
  let g := W.openImm U ≫ f
  have : IsImmersion g.hom := by unfold g; rw [SFT.comp_hom]; infer_instance
  have mem (z : Z.ratPt) : z ∈ Set.range g.pt ↔ z.val.support ∈ (J i).support ∧
      ∀ k, k ≠ i → z.val.support ∉ (J k).support := by
    rw [g.mem_range_analytic_pt]
    change _ ↔ z.val.support ∈ ((J i).support : Set Z.X) ∧ _
    rw [← hf]
    constructor
    · rintro ⟨a,rfl'⟩
      have eq : f.hom a.val = z.val.support := rfl'
      rw [← eq]
      exact ⟨Set.mem_range_self _,fun k hk => Set.mem_iInter.mp
        (show f.hom a.val ∈ V from a.property) ⟨k,hk⟩⟩
    · rintro ⟨⟨a,ha⟩,h⟩
      have hu : a ∈ U := by
        change f.hom a ∈ V
        rw [ha]
        exact Set.mem_iInter.mpr fun k => h k.val k.property
      exact ⟨⟨a,hu⟩,ha⟩
  obtain ⟨a,rfl⟩ := (mem x).mpr ⟨hx,hx'⟩
  obtain ⟨b,rfl⟩ := (mem y).mpr ⟨hy,hy'⟩
  have : Nonempty (W.openSub U).X := ⟨a.val.support⟩
  have : IrreducibleSpace (W.openSub U).X := (W.openImm U).hom.isOpenEmbedding.irreducibleSpace
  have := ret_ratPt_connected (W.openSub U)
  have act (z : (W.openSub U).ratPt) := (mem (g.pt z)).mp ⟨z,rfl⟩
  have loc (z : (W.openSub U).ratPt) : ∃ t : C(Fin 1 → Circle,A.ratPt),
      IsNormalTorus w J (g.pt z) (fun _ => i) t ∧ ∀ᶠ u in 𝓝 z,
        ∀ t', IsNormalTorus w J (g.pt u) (fun _ => i) t' → t'.Homotopic t := by
    obtain ⟨t,ht,hl⟩ := locally_normalTorus (hs.sncAt _) he (oneAxis (act z).1 (act z).2)
    refine ⟨t,ht,?_⟩
    filter_upwards [((g.continuous_pt _).tendsto z).eventually hl] with u hu
    exact hu (fun _ => (act u).1)
  choose t ht hl using loc
  have lc : IsLocallyConstant (fun z => T.Homotopic (t z)) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro z
    filter_upwards [hl z] with u hu
    have tr := hu _ (ht u)
    exact propext ⟨fun h => h.trans tr,fun h => h.trans tr.symm⟩
  have h : T.Homotopic (t b) := (lc.apply_eq_of_preconnectedSpace a b) ▸
    (hl a).self_of_nhds T hT
  exact h.trans ((hl b).self_of_nhds T' hT').symm

variable {G : Type} [Group G]

private theorem single_word [IsOpenImmersion w.hom] [ConnectedSpace A.X]
    (hs : Z.π.SNC J) (he : ∀ z, z ∈ (Set.range w.hom)ᶜ ↔ ∃ k, z ∈ (J k).support)
    {a : A.ratPt} (σ : FundamentalGroup A.ratPt a →* G)
    {b : Arc (𝟙 Z) (Set.range w.hom)ᶜ} (hb : Single J i b)
    (h1 : analyticOrderAt b.trace 0 = (1 : ℕ∞)) :
    ∃ (T : C(Fin 1 → Circle,A.ratPt)) (p : Path a (T 1)),
      IsNormalTorus w J (arcCentre b) (fun _ => i) T ∧
      (ArcTrivial w σ b ↔ σ (word (basedAxes T p) (fun _ => 1)) = 1) := by
  let d : Fin 1 ≃ Scheme.Hom.active b.center J := oneAxis hb.1 hb.2
  let F := normalSlice hs he b d
  let v := PathGeneration.LocalSystem.inner 1 F.pos
  let T := normalTorus F.cont v.property
  have := ret_ratPt_connected A
  have := ret_ratPt_locallyPathConnected A
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A.ratPt)
  let p := PathConnectedSpace.somePath a (T 1)
  refine ⟨T,p,⟨F.χ,F.R,F.cont,v,v.property,normalSlice_germ hs he b d,rfl⟩,?_⟩
  have bound := (b.order_of_branches hs he F.branches F.analytic).trans h1.le
  obtain ⟨hfin,hle⟩ := orders_of_product (r := 1) F.analytic bound
  have one (k : Fin 1) : analyticOrderNatAt (F.φ k) 0 = 1 := by
    refine le_antisymm ((Finset.single_le_sum (f := fun u => analyticOrderNatAt (F.φ u) 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans hle) ?_
    apply Nat.pos_of_ne_zero
    rw [← (Nat.cast_ne_zero (R := ℕ∞)),Nat.cast_analyticOrderNatAt (hfin k)]
    exact (F.analytic k).analyticOrderAt_ne_zero.mpr (F.zero k)
  rw [← clean_iff_arcTrivial hs he,clean_iff_slice_word hs he F v.property p,map_word]
  simp only [one,T]

/-- Reinterpret the same transverse parameter as an arc on the base of
`w`. Its order there is one even at points of high ramification over `Y`. -/
private def upstairs {μ : Z ⟶ Y} {E : Set Y.X} (eq : μ.hom ⁻¹' E = (Set.range w.hom)ᶜ)
    (b : Arc μ E) : Arc (𝟙 Z) (Set.range w.hom)ᶜ where
  p := b.p
  hol := b.hol
  basePoint := b.basePoint
  hit := by rw [← eq]; exact b.hit
  t := b.t
  regular := b.regular
  upstairs := by rw [← eq]; exact b.upstairs
  param := b.param
  f := b.t
  equation := b.regular
  downstairs := by rw [← eq]; exact b.upstairs

private theorem upstairs_order {μ : Z ⟶ Y} {E : Set Y.X}
    (eq : μ.hom ⁻¹' E = (Set.range w.hom)ᶜ) (b : Arc μ E) :
    analyticOrderAt (upstairs eq b).trace 0 = (1 : ℕ∞) := by
  have he : (upstairs eq b).trace =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [b.param] with z hz
    change ((SFT.Hom.hom (𝟙 Z)).pt (b.p z)).eval b.t = id z
    rw [SFT.id_hom,Scheme.pt.pt_id]
    exact hz
  rw [analyticOrderAt_congr he,analyticOrderAt_id]

private theorem of_order_one [IsOpenImmersion w.hom] [ConnectedSpace A.X]
    (hs : Z.π.SNC J) (he : ∀ z, z ∈ (Set.range w.hom)ᶜ ↔ ∃ k, z ∈ (J k).support)
    (hi : IsIrreducible ((J i).support : Set Z.X))
    {a : A.ratPt} (σ : FundamentalGroup A.ratPt a →* G)
    {b c : Arc (𝟙 Z) (Set.range w.hom)ᶜ} (hb : Single J i b) (hc : Single J i c)
    (hb1 : analyticOrderAt b.trace 0 = 1) (hc1 : analyticOrderAt c.trace 0 = 1) :
    ArcTrivial w σ b ↔ ArcTrivial w σ c := by
  obtain ⟨T,p,hT,iff₁⟩ := single_word hs he σ hb hb1
  obtain ⟨U,q,hU,iff₂⟩ := single_word hs he σ hc hc1
  have hom := prime_tori_homotopic hs he hi (x := arcCentre b) (y := arcCentre c)
    hb.1 hc.1 hb.2 hc.2 hT hU
  have conj := σ.map_isConj (ConjClasses.mk_eq_mk_iff_isConj.mp
    (basedWord_homotopic hom p q (fun _ => 1)))
  rw [iff₁,iff₂]
  constructor
  · intro h; rw [h] at conj; exact isConj_one_right.mp conj
  · intro h; rw [h] at conj; exact isConj_one_right.mp conj.symm

variable {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y} {ρ : A ⟶ O}
    {o : O.ratPt} {test : Arc μ (Set.range j.hom)ᶜ → Prop}

private theorem trivial_upstairs [ConnectedSpace A.X] [IsOpenImmersion w.hom]
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (σ : FundamentalGroup O.ratPt o →* G) {a : A.ratPt} (q : Path o (ρ.pt a))
    (b : Arc μ (Set.range j.hom)ᶜ) :
    ArcTrivial j σ b ↔ ArcTrivial w (restrictRep σ ⟨ρ.pt,ρ.continuous_pt _⟩ (a := a) q)
      (upstairs (complement_of_square pb) b) := by
  obtain ⟨R,u,hR,hu,hp⟩ := b.punctured_lift w (complement_of_square pb)
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  have := ret_ratPt_connected A
  have := ret_ratPt_locallyPathConnected A
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := A.ratPt)
  let p := PathConnectedSpace.somePath a (u s)
  have hp' : ∀ z ∈ punctured R, (w.pt (u z)).val =
       (SFT.Hom.hom (𝟙 Z)).pt ((upstairs (complement_of_square pb) b).p z) := by
    intro z hz; rw [SFT.id_hom,Scheme.pt.pt_id]; exact hp z hz
  rw [arcTrivial_iff_disc hu hp' hs hsR p,Disc.monodromy_restrict]
  apply arcTrivial_iff_disc
  have hc : w ≫ μ = ρ ≫ j := SFT.Hom.ext pb.w.symm
  intro z hz
  change ((ρ ≫ j).pt (u z)).val = _
  rw [← hc]; exact congrArg μ.hom.pt (hp z hz)

/-- Triviality is constant along an entire prime of this sheet, even when
its image is in a crossing or the ramification index exceeds one. -/
theorem trivial_same_prime [ConnectedSpace O.X] [ConnectedSpace A.X] [IsOpenImmersion w.hom]
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (σ : FundamentalGroup O.ratPt o →* G) (P : Split μ (Set.range j.hom)ᶜ test)
    {k : Fin P.n} {b c : Arc μ (Set.range j.hom)ᶜ} (hb : Single P.J k b) (hc : Single P.J k c) :
    ArcTrivial j σ b ↔ ArcTrivial j σ c := by
  have := ret_ratPt_connected A
  let a := Classical.arbitrary A.ratPt
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let q := PathConnectedSpace.somePath o (ρ.pt a)
  have hs : Z.π.SNC P.J := μ.over ▸ P.hs
  have he (z : Z.X) : z ∈ (Set.range w.hom)ᶜ ↔ ∃ l, z ∈ (P.J l).support := by
    rw [← complement_of_square pb]; exact P.support z
  rw [trivial_upstairs pb σ q b,trivial_upstairs pb σ q c]
  exact of_order_one hs he (P.irred k) _ hb hc (upstairs_order _ b) (upstairs_order _ c)

omit [IsOpenImmersion j.hom] in
/-- If a prime is not mapped into a closed set, it has a genuine transverse
arc at a complex point off the inverse image and off all other primes. -/
theorem arc_off {D : Set Y.X} (hD : IsClosed D) (hj : NC Y.π (Set.range j.hom)ᶜ)
    (P : Split μ (Set.range j.hom)ᶜ test) {k : Fin P.n}
    (h : ¬ Set.MapsTo μ.hom (P.J k).support D) :
    ∃ b : Arc μ (Set.range j.hom)ᶜ, Single P.J k b ∧ b.center ∉ D := by
  have := P.hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (μ.hom ≫ Y.π)
  have lab := P.hs.cartierLabels P.irred
  let V : Set Z.X := ⋂ l : {l // l ≠ k}, ((P.J l.val).support : Set Z.X)ᶜ
  have ho : IsOpen V := isOpen_iInter_of_finite fun l => (P.J l.val).support.isClosed.isOpen_compl
  have hn : (((P.J k).support : Set Z.X) ∩ (V ∩ (μ.hom ⁻¹' D)ᶜ)).Nonempty := by
    refine ⟨(P.irred k).genericPoint,(lab.generic k).mem,Set.mem_iInter.mpr ?_,?_⟩
    · intro l hl
      exact l.property (lab.injective (lab.eq_of_mem (lab.coheight k) hl).symm)
    · intro hg
      exact h fun _ hx => ((lab.generic k).specializes hx).mem_closed
        (hD.preimage μ.hom.continuous) hg
  obtain ⟨x,hx,hV,hxD⟩ := SFT.exists_ratPt_mem (X := Z) hn
    ((P.J k).support.isClosed.isLocallyClosed.inter
      (ho.inter (hD.preimage μ.hom.continuous).isOpen_compl).isLocallyClosed)
  obtain ⟨b,hb,h0⟩ := arc_at hj P x hx (fun l hl => Set.mem_iInter.mp hV ⟨l,hl⟩)
  refine ⟨b,hb,?_⟩
  change μ.hom (b.p 0).support ∉ D
  rw [h0]; exact hxD

omit [IsOpenImmersion j.hom] in
/-- Pulling back a Cartier support contained in the old boundary gives a
union of whole primes of the resolved boundary, also over the crossings. -/
theorem prime_through {D : Set Y.X} (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ)
    (P : Split μ (Set.range j.hom)ᶜ test) {x : Z.X} (hx : μ.hom x ∈ D) :
    ∃ k, x ∈ (P.J k).support ∧ Set.MapsTo μ.hom (P.J k).support D := by
  have := P.hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (μ.hom ≫ Y.π)
  let K := (boundaryIdeal D).comap μ.hom
  have mem (z : Z.X) : z ∈ K.support ↔ μ.hom z ∈ D := by
    unfold K
    rw [support_comap]
    exact mem_support_boundaryIdeal hd.isClosed
  have hc : K.IsCartier := by
    refine isCartier_of_support P.hs.isCartier ?_ ?_
    · intro z hz
      exact Set.mem_iUnion.mpr ((P.support z).mp (hoff ((mem z).mp hz)))
    · intro z
      exact ⟨_,((cuts_boundary hd.isCartier).comap μ.hom).stalk z⟩
  obtain ⟨y,hxy,hy⟩ := Scheme.IdealSheafData.exists_maximal_ge ((mem x).mpr hx)
  have hyD := (mem y).mp hy.1
  obtain ⟨k,hk⟩ := (P.support y).mp (hoff hyD)
  have lab := P.hs.cartierLabels P.irred
  have eq := lab.eq_of_mem (hc.coheight hy) hk
  refine ⟨k,(show y ⤳ x from hxy).mem_closed (P.J k).support.isClosed hk,?_⟩
  intro z hz
  rw [eq] at hyD
  exact ((lab.generic k).specializes hz).mem_closed (hd.isClosed.preimage μ.hom.continuous) hyD

end SheetTest

namespace SheetTest
variable {G : Type} [Group G] {n : ℕ}

private theorem finite_word (g : Fin n → G) (comm : ∀ i j, Commute (g i) (g j))
    (fin : ∀ i, IsOfFinOrder (g i)) (a : Fin n → ℕ) : IsOfFinOrder (word g a) := by
  let m := ∏ i, orderOf (g i)
  have hm : 0 < m := Finset.prod_pos fun i _ => (fin i).orderOf_pos
  have hpow (i : Fin n) : g i ^ m = 1 := by
    obtain ⟨k,hk⟩ := show orderOf (g i) ∣ m from Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    rw [hk,pow_mul,pow_orderOf_eq_one,one_pow]
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m,hm,?_⟩
  rw [← word_powered g comm a m]
  simp [word,hpow]

variable {O Y Z : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {μ : Z ⟶ Y} {o : O.ratPt} {ι : Type} {I : ι → Y.X.IdealSheafData} {D : Set Y.X}

/-- Finitely many coordinate meridians downstairs control all actual
arcs with centre off `D` on any model, for the original representation.
No bound on contact orders and no common torsion exponent are needed. -/
theorem arcFinite_of_finite_axes [ConnectedSpace O.X]
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    (τ : FundamentalGroup O.ratPt o →* G) (T : TorusFamily j I ((Set.range j.hom)ᶜ \ D))
    (p : ∀ c, Path o (T.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (τ (basedAxes (T.torus c) (p c) i)))
    (b : Arc μ (Set.range j.hom)ᶜ) (ho : b.center ∉ D) : ArcFinite j τ b := by
  obtain ⟨r,l,hr,hl,hp⟩ := exists_projected_arc b
  obtain ⟨s,h₀,h₁⟩ := exists_between hr
  obtain ⟨d,hd,ed⟩ := b.projected_germ
  have hg : (j.pt ∘ l) =ᶠ[𝓝[≠] (0 : ℂ)] d := by
    have near : ∀ᶠ z in 𝓝 (0 : ℂ), ‖z‖ < r := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz using mem_ball_zero_iff.mp hz
    filter_upwards [self_mem_nhdsWithin,near.filter_mono nhdsWithin_le_nhds,
      ed.filter_mono nhdsWithin_le_nhds] with z hz hz' eq
    exact Subtype.ext ((hp z ⟨hz,hz'⟩).trans eq.symm)
  have hit : (d 0).val.support ∈ (Set.range j.hom)ᶜ \ D := by
    rw [ed.self_of_nhds,Scheme.pt.support_pt]
    exact ⟨b.hit,ho⟩
  obtain ⟨c,a,t,ht,hom⟩ := T.covers (d 0) hit
  obtain ⟨k,_,tr⟩ := disc_normal_word (hs.sncAt _) he hl h₀ h₁ hd hg a ht
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let q := PathConnectedSpace.somePath o (l s)
  refine ⟨r,l,s,hl,h₀,h₁,q,hp,?_⟩
  rw [Disc.finite_iff_circle]
  have conj := (tr.trans (LoopTransport.of_tori hom k)).word_isConj τ q (p c)
  exact conj.symm.isOfFinOrder (finite_word _
    (fun i u => (basedAxes_commute _ _ i u).map τ) (fin c) k)

end SheetTest

namespace SheetModel
variable {S : Scheme.{0}} {R : Atlas S} {J : ComplexAtlas R} {O Y A : SchFT ℂ}
    {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E}
    {W : Window J.source J.target X O.ratPt} {hf : IsCoveringMap f} {h : J.Laws f L}
    {π : A ⟶ O} {j : O ⟶ Y} [IsOpenImmersion j.hom] {m l s : ℕ} {D : Set Y.X}
    (B : SheetModel π j (AtlasArc W hf h j) m)

/-- The disc test forces activity over `D` on the same sheet. One point
of the open stratum over `D` suffices for this implication. -/
theorem selected_of_discTest (dt : DiscTest W hf h j D) {i : Fin B.boundary.n}
    {b : Arc B.μ (Set.range j.hom)ᶜ} (hb : Single B.boundary.J i b) (hx : b.center ∈ D) :
    i ∈ B.boundary.selected := by
  have := B.inc
  have : IsOpenImmersion (SFT.Hom.hom (𝟙 B.Z)) := by rw [SFT.id_hom]; infer_instance
  let x : B.Z.ratPt := ⟨b.p 0,b.basePoint.self_of_nhds⟩
  refine (B.boundary.active i).mpr ⟨b,hb,fun ht => ?_⟩
  exact dt.avoids B.square (𝟙 B.Z) B.w B.μ (Category.comp_id _)
    (SFT.Hom.ext B.square.w.symm) b x (by
      change b.p 0 = (SFT.Hom.hom (𝟙 B.Z)).pt (b.p 0)
      rw [SFT.id_hom,Scheme.pt.pt_id]) ht hx

/-- Global support inclusion, including the crossings of the resolved
boundary. No positivity or monodromy comparison is required here. -/
theorem preimage_subset_of_discTest (dt : DiscTest W hf h j D)
    (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) :
    B.μ.hom ⁻¹' D ⊆ B.boundary.divisor := by
  intro x hx
  obtain ⟨i,hi,hmap⟩ := SheetTest.prime_through hd hoff B.boundary hx
  obtain ⟨b,hb⟩ := B.boundary.realized i
  exact ⟨⟨i,B.selected_of_discTest dt hb (hmap hb.1)⟩,hi⟩

section Log
variable [Smooth Y.π] [PreconnectedSpace Y.X]

/-- The inclusion from the disc test yields the logarithmic Jacobian
section directly on the given model, without a graph construction. -/
theorem log_eff_of_discTest (dt : DiscTest W hf h j D)
    (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) :
    Eff (logCanonical (B.μ.hom ≫ Y.π) B.boundary.divisor / B.μ.hom.lineMap (logCanonical Y.π D)) := by
  have := B.integral
  have := B.irr
  have := B.inc
  have := B.et
  have := B.boundary.crossings.smooth
  apply eff_of_support B.μ.hom rfl hd B.boundary.crossings.nc
    (B.preimage_subset_of_discTest dt hd hoff)
  let x := Classical.arbitrary B.C.X
  have : Etale (B.w.hom ≫ B.μ.hom) := by rw [← B.square.w]; infer_instance
  refine ⟨B.w.hom x,((B.w.hom ≫ B.μ.hom).etaleAt x).of_open,fun he => ?_⟩
  have hx := B.boundary.subset he
  rw [complement_of_square B.square] at hx
  exact hx (Set.mem_range_self _)

/-- A comparison with the downstairs log canonical line at exponent one. -/
theorem comparison_of_discTest (dt : DiscTest W hf h j D)
    (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) :
    B.Comparison (logCanonical Y.π D) 1 := by
  have := B.integral
  unfold Comparison
  rw [pow_one]
  exact approximable_of_qEff (B.log_eff_of_discTest dt hd hoff).qEff

end Log

variable [Smooth Y.π] [IsIntegral Y.X]

/-- Coefficients and the exponent can be fixed downstairs. A rationally
effective comparison suffices, even if only a positive multiple has a section. -/
theorem comparison_of_discTest_qEff (dt : DiscTest W hf h j D)
    (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ) {H : Y.X.Line}
    (sec : QEff (logCanonical Y.π D ^ l / H)) : B.Comparison H l := by
  have := B.integral
  have := dominant_of_etale_point B.point
  have jac := (B.log_eff_of_discTest dt hd hoff).pow l
  have pull := sec.pull B.μ.hom
  rw [map_div,map_pow] at pull
  have q := jac.qEff.mul pull
  rw [div_pow,div_mul_div_cancel] at q
  exact approximable_of_qEff q

/-- Feed the comparison on this very sheet to the coefficient estimate
`B.ram` in `SheetModel.sheet`. -/
theorem sheet_of_discTest (M : SheetModel π j (AtlasArc W hf h j) (l * s))
    (dt : DiscTest W hf h j D) (hd : NC Y.π D) (hoff : D ⊆ (Set.range j.hom)ᶜ)
    (hj : NC Y.π (Set.range j.hom)ᶜ) {H : Y.X.Line} (hl : 0 < l) (hs : 0 < s)
    (big : Big (H ^ s / boundaryLine (Set.range j.hom)ᶜ))
    (sec : QEff (logCanonical Y.π D ^ l / H)) : GeneralTypeSheet A :=
  M.sheet hj hl hs big (M.comparison_of_discTest_qEff dt hd hoff sec)

end SheetModel

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames
attribute [local instance] discreteGL discreteGL_spec FinitePatch.irr FinitePatch.sm
  SelectedFrame.Restriction.top
namespace SelectedFrame.Restriction
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (r : F.Restriction)
    {Y A : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : A ⟶ P.O} {m : ℕ} {D : Set Y.X}
    (B : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) m)
    {i : Fin B.boundary.n} {b : Arc B.μ (Set.range j.hom)ᶜ}

omit [IsOpenImmersion j.hom] in
private theorem atlas_trivial (c : Arc B.μ (Set.range j.hom)ᶜ) :
    AtlasArc F.B F.C.covering F.C.laws j c ↔ ArcTrivial j r.monodromy c :=
  (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o c).trans
    (trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
      r.comparison r.chains r.x c).symm

include r in
/-- Every transverse arc of the prime tests selection. The branch is fixed,
but neither its point nor the choice of disc, radius or path is prescribed. -/
theorem selected_iff_not_atlasArc (hb : Single B.boundary.J i b) :
    i ∈ B.boundary.selected ↔ ¬ AtlasArc F.B F.C.covering F.C.laws j b := by
  have := B.irr
  have := B.inc
  refine ⟨fun hi h => ?_,fun hn => (B.boundary.active i).mpr ⟨b,hb,hn⟩⟩
  obtain ⟨c,hc,hn⟩ := (B.boundary.active i).mp hi
  exact hn ((r.atlas_trivial B c).mpr ((SheetTest.trivial_same_prime B.square r.monodromy
    B.boundary hb hc).mp ((r.atlas_trivial B b).mp h)))

variable {K : Type} [Group K] (τ : FundamentalGroup P.O.ratPt r.o →* K)
    (κ : K →* F.C.loopGroup r.b) (hσ : κ.comp τ = r.monodromy)
    (tf : TorsionFreeOn r.monodromy (B.v ≫ π))

include hσ tf in
/-- Only the forward map on coefficients is used to exclude a finite-image
witness from the active locus. No hypothesis on its kernel is needed. -/
theorem not_selected_of_original_finite (hb : Single B.boundary.J i b)
    (fin : ArcFinite j τ b) : i ∉ B.boundary.selected := by
  intro hi
  apply (r.selected_iff_not_atlasArc B hb).mp hi
  apply (r.atlas_trivial B b).mpr
  apply (arcTrivial_iff_arcFinite tf B.square b).mpr
  rw [← hσ]
  obtain ⟨R,l,s,hl,hs,hsR,p,hp,hf⟩ := fin
  refine ⟨R,l,s,hl,hs,hsR,p,hp,?_⟩
  rw [Disc.finite_iff_circle] at hf ⊢
  exact κ.isOfFinOrder hf

include hσ tf in
/-- For a torsion kernel the converse holds as well. This uses just the
restriction to `B.C` supplied by `deep_model`, with no further quotient. -/
theorem selected_iff_not_original_finite (hk : ∀ g, κ g = 1 → IsOfFinOrder g)
    (hb : Single B.boundary.J i b) : i ∈ B.boundary.selected ↔ ¬ ArcFinite j τ b := by
  refine ⟨fun hi fin => r.not_selected_of_original_finite B τ κ hσ tf hb fin hi,fun hn => ?_⟩
  apply (r.selected_iff_not_atlasArc B hb).mpr
  intro ht
  have h := (r.atlas_trivial B b).mp ht
  rw [← hσ] at h
  obtain ⟨R,l,s,hl,hs,hsR,p,hp,h1⟩ := h
  apply hn
  refine ⟨R,l,s,hl,hs,hsR,p,hp,?_⟩
  rw [Disc.finite_iff_circle]
  exact hk _ ((Disc.monodromy_eq_one_iff _ hl hs hsR p).mp h1)

include hσ tf in
/-- One finite witness on a prime suffices, even if the centre of that
witness was not fixed in advance. -/
theorem selected_mapsTo_of_witness
    (fin : ∀ k : Fin B.boundary.n, ¬ Set.MapsTo B.μ.hom (B.boundary.J k).support D →
      ∃ c : Arc B.μ (Set.range j.hom)ᶜ, Single B.boundary.J k c ∧ ArcFinite j τ c) :
    ∀ k ∈ B.boundary.selected, Set.MapsTo B.μ.hom (B.boundary.J k).support D := by
  intro k hk
  by_contra hn
  obtain ⟨c,hc,hfin⟩ := fin k hn
  exact r.not_selected_of_original_finite B τ κ hσ tf hc hfin hk

include hσ tf in
/-- The entire image of every active prime lies in `D`. Only an ordinary
closed set is required, and the finite-image test is restricted to single
arcs centred away from `D`. -/
theorem selected_mapsTo_of_finite_off (hj : NC Y.π (Set.range j.hom)ᶜ) (hD : IsClosed D)
    (fin : ∀ k : Fin B.boundary.n, ∀ c : Arc B.μ (Set.range j.hom)ᶜ,
      Single B.boundary.J k c → c.center ∉ D → ArcFinite j τ c) :
    ∀ k ∈ B.boundary.selected, Set.MapsTo B.μ.hom (B.boundary.J k).support D := by
  apply r.selected_mapsTo_of_witness B τ κ hσ tf
  intro k hn
  obtain ⟨c,hc,ho⟩ := SheetTest.arc_off hD hj B.boundary hn
  exact ⟨c,hc,fin k c hc ho⟩

include hσ tf in
/-- Version for the support of the whole selected divisor, including
intersections with omitted components. -/
theorem image_subset_of_finite_off (hj : NC Y.π (Set.range j.hom)ᶜ) (hD : IsClosed D)
    (fin : ∀ k : Fin B.boundary.n, ∀ c : Arc B.μ (Set.range j.hom)ᶜ,
      Single B.boundary.J k c → c.center ∉ D → ArcFinite j τ c) :
    B.μ.hom '' B.boundary.divisor ⊆ D := by
  rintro _ ⟨x,⟨k,hx⟩,rfl⟩
  exact r.selected_mapsTo_of_finite_off B τ κ hσ tf hj hD fin k.val k.property hx

include hσ tf in
/-- The exact finite-image criterion for carrying the active support into
`D`. The kernel condition enters only in recovering original finiteness. -/
theorem image_subset_iff_finite_off (hk : ∀ g, κ g = 1 → IsOfFinOrder g)
    (hj : NC Y.π (Set.range j.hom)ᶜ) (hD : IsClosed D) :
    B.μ.hom '' B.boundary.divisor ⊆ D ↔
    ∀ k : Fin B.boundary.n, ∀ c : Arc B.μ (Set.range j.hom)ᶜ,
      Single B.boundary.J k c → c.center ∉ D → ArcFinite j τ c := by
  refine ⟨?_,r.image_subset_of_finite_off B τ κ hσ tf hj hD⟩
  intro h k c hc ho
  by_contra hn
  have hsel := (r.selected_iff_not_original_finite B τ κ hσ tf hk hc).mpr hn
  exact ho (h ⟨_,⟨⟨k,hsel⟩,hc.1⟩,rfl⟩)

include hσ tf in
/-- The two tests control opposite inclusions. Together they identify
the selected support on the actual sheet, including all crossings. -/
theorem divisor_eq_preimage (hj : NC Y.π (Set.range j.hom)ᶜ) (hd : NC Y.π D)
    (hoff : D ⊆ (Set.range j.hom)ᶜ) (dt : DiscTest F.B F.C.covering F.C.laws j D)
    (fin : ∀ k : Fin B.boundary.n, ∀ c : Arc B.μ (Set.range j.hom)ᶜ,
      Single B.boundary.J k c → c.center ∉ D → ArcFinite j τ c) :
    B.boundary.divisor = B.μ.hom ⁻¹' D := by
  apply Set.Subset.antisymm _ (B.preimage_subset_of_discTest dt hd hoff)
  exact Set.image_subset_iff.mp (r.image_subset_of_finite_off B τ κ hσ tf hj hd.isClosed fin)

include hσ tf in
/-- On an integral target the projective map is onto, so the two tests
also determine the exact downstairs image of the selected divisor. -/
theorem image_eq [IsIntegral Y.X] (hj : NC Y.π (Set.range j.hom)ᶜ) (hd : NC Y.π D)
    (hoff : D ⊆ (Set.range j.hom)ᶜ) (dt : DiscTest F.B F.C.covering F.C.laws j D)
    (fin : ∀ k : Fin B.boundary.n, ∀ c : Arc B.μ (Set.range j.hom)ᶜ,
      Single B.boundary.J k c → c.center ∉ D → ArcFinite j τ c) :
    B.μ.hom '' B.boundary.divisor = D := by
  have := B.integral
  have := dominant_of_etale_point B.point
  have := B.rel
  have := IsProjective.isProper B.μ.hom
  have sur : Function.Surjective B.μ.hom := fun y =>
    B.μ.hom.isClosedMap.isClosed_range.closure_subset (B.μ.hom.denseRange y)
  rw [r.divisor_eq_preimage B τ κ hσ tf hj hd hoff dt fin,sur.image_preimage]

variable {ι : Type} {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    (T : TorusFamily j I ((Set.range j.hom)ᶜ \ D)) (p : ∀ c, Path r.o (T.torus c 1))
    (fin : ∀ c i, IsOfFinOrder (τ (basedAxes (T.torus c) (p c) i)))

include hσ tf hs he fin in
/-- A finite list of original meridian tests on the old compactification
works uniformly for any torsion-free sheet. The family exists by
`TorusFamily.exists_of_snc` and uses only strata outside `D`. -/
theorem selected_mapsTo_of_finite_axes (hD : IsClosed D) :
    ∀ k ∈ B.boundary.selected, Set.MapsTo B.μ.hom (B.boundary.J k).support D := by
  have hj := SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from ⟨ι,I,hs,he⟩)
  exact r.selected_mapsTo_of_finite_off B τ κ hσ tf hj hD fun _ c _ =>
    SheetTest.arcFinite_of_finite_axes hs he τ T p fin c

include hσ tf hs he fin in
/-- An exact image criterion with all monodromy tests downstairs. -/
theorem image_eq_of_finite_axes [IsIntegral Y.X] (hd : NC Y.π D)
    (hoff : D ⊆ (Set.range j.hom)ᶜ) (dt : DiscTest F.B F.C.covering F.C.laws j D) :
    B.μ.hom '' B.boundary.divisor = D := by
  have hj := SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from ⟨ι,I,hs,he⟩)
  exact r.image_eq B τ κ hσ tf hj hd hoff dt fun _ c _ =>
    SheetTest.arcFinite_of_finite_axes hs he τ T p fin c

end SelectedFrame.Restriction

#print axioms SheetTest.trivial_same_prime
#print axioms SheetTest.arcFinite_of_finite_axes
#print axioms SheetModel.preimage_subset_of_discTest
#print axioms SheetModel.comparison_of_discTest
#print axioms SheetModel.sheet_of_discTest
#print axioms SelectedFrame.Restriction.selected_mapsTo_of_finite_off
#print axioms SelectedFrame.Restriction.image_subset_iff_finite_off
#print axioms SelectedFrame.Restriction.divisor_eq_preimage
#print axioms SelectedFrame.Restriction.selected_mapsTo_of_finite_axes
#print axioms SelectedFrame.Restriction.image_eq_of_finite_axes
end Positive.Active
end
