import SixKltFibre

/-!
# §6.1. Which finite groups occur on the resolution fibres?

On a single detector the group of ambient lift germs is the **entire** deck
stabilizer of any one normalization branch. The branch and the base point
of the loops can be chosen independently. Stabilizers can only increase
under specialization: use the closed diagonals for the finitely many deck
maps, then properness to control all the points above a neighbourhood.

`finite_prime_test` reduces local lifting on the entire base to finitely
many one-point incidences. `prime_centres` locates the projected singular
centre in the closure of the locus of the *same* prime, without assuming
that the complement of the isomorphism open is discrete. No fundamental
group comparison or fixed-point theorem for klt is assumed.
-/

noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

namespace Positive.TheoremSix.KltFibrePrime
open KltGerm KltTransport KltFibre KltTopology KltLocalFixed
open private closed_image_pt diagonal_pt from SixKltFibre
open private over_pow from SixKltLocalFixed
open private lift_normalization from SixKltGerm
open private preserve from SixKltTransport
local notation "s₀" => Sp.pt (RingHom.id ℂ)

section Deck
variable {A Y X N : Scheme.{0}}

/-- Evaluation at one geometric point separates even deck endomorphisms. -/
private theorem deck_ext (e : A ⟶ Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    {b d : End A} (be : b ≫ e = e) (de : d ≫ e = e) (z : A.pt ℂ)
    (eq : b.pt z = d.pt z) : b = d := by
  let k := orderOf d - 1
  have per : d ^ k * d = 1 := by
    rw [← pow_succ,show k + 1 = orderOf d from Nat.sub_add_cancel (deck_order_pos e d de z)]
    exact pow_orderOf_eq_one d
  have fix : d ^ k * b = 1 := by
    apply deck_eq_one_of_fixed e _ _ z
    · rw [End.mul_def,Scheme.pt.pt_comp,eq,← Scheme.pt.pt_comp,← End.mul_def,per,End.one_def]
      exact Scheme.pt.ext (Category.comp_id _)
    · rw [End.mul_def,Category.assoc,over_pow e de,be]
  have inv : d * d ^ k = 1 := (Commute.self_pow d k).eq.trans per
  calc
    b = d * (d ^ k * b) := by rw [← mul_assoc,inv,one_mul]
    _ = d := by rw [fix,mul_one]

private theorem finite_deck (e : A ⟶ Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (z : A.pt ℂ) : Finite {d : End A // d ≫ e = e} := by
  have := e.finite_pointsFiber (e.pt z)
  let v : {d : End A // d ≫ e = e} → {w : A.pt ℂ // e.pt w = e.pt z} :=
    fun d ↦ ⟨d.val.pt z,by rw [← Scheme.pt.pt_comp,d.property]⟩
  exact Finite.of_injective v fun b d eq ↦ Subtype.ext
    (deck_ext e b.property d.property z (congrArg Subtype.val eq))

/-- Incidence is closed on the source of the modification. Only the
relative diagonal is used, so the original base need not be separated. -/
private theorem coincidence (u : A ⟶ N) (r : N ⟶ X) [IsSeparated r]
    (d : End A) (dg : d ≫ u ≫ r = u ≫ r) :
    ∃ T : Set A, IsClosed T ∧ ∀ z : A.pt ℂ,
      z.support ∈ T ↔ u.pt (d.pt z) = u.pt z := by
  let l := pullback.lift (d ≫ u) u ((Category.assoc d u r).trans dg)
  refine ⟨l ⁻¹' range (pullback.diagonal r),
    (pullback.diagonal r).isClosedEmbedding.isClosed_range.preimage l.continuous,?_⟩
  intro z
  rw [mem_preimage,← Scheme.pt.support_pt,diagonal_pt,← Scheme.pt.pt_comp,← Scheme.pt.pt_comp,
    pullback.lift_fst,pullback.lift_snd,Scheme.pt.pt_comp]

/-- Control *all* the closed incidences at once, including at fibres which
have positive dimension. No selection of a continuous section is needed. -/
private theorem specialize (g : A ⟶ X) [IsProper g] (x : X.pt ℂ)
    {J : Type} [Finite J] (T : J → Set A) (cl : ∀ j, IsClosed (T j)) :
    ∃ U : X.Opens, x.support ∈ U ∧ ∀ z : A.pt ℂ, (g.pt z).support ∈ U →
      ∃ v : g.An x, ∀ j, z.support ∈ T j → v.val.support ∈ T j := by
  let W (v : g.An x) := ⋂ j : {j : J // v.val.support ∉ T j}, (T j.val)ᶜ
  let V := ⋃ v, W v
  have ho : IsOpen V := isOpen_iUnion fun v ↦
    isOpen_iInter_of_finite fun j ↦ (cl j.val).isOpen_compl
  refine ⟨⟨(g '' Vᶜ)ᶜ,(g.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩,?_,?_⟩
  · intro bad
    obtain ⟨a,ha,hb⟩ := (closed_image_pt g ho.isClosed_compl x).mp bad
    exact hb (mem_iUnion.mpr ⟨⟨a,ha⟩,mem_iInter.mpr fun j ↦ j.property⟩)
  intro z hz
  have mem : z.support ∈ V := by
    by_contra h
    exact hz ⟨z.support,h,(Scheme.pt.support_pt g z).symm⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp mem
  exact ⟨v,fun j hj ↦ by_contra fun h ↦ mem_iInter.mp hv ⟨j,h⟩ hj⟩

private theorem factor {G H B : Type} [Group G] [Group H] [Monoid B]
    (f : G →* B) (g : H →* B) (fi : Function.Injective f) (gi : Function.Injective g)
    (sub : range f ⊆ range g) : ∃ b : G →* H, Function.Injective b := by
  choose v hv using fun k : G ↦ show ∃ l, g l = f k from sub (mem_range_self k)
  let b : G →* H := {
    toFun := v
    map_one' := gi (by rw [hv,map_one,map_one])
    map_mul' := fun x y ↦ gi (by rw [hv,map_mul,map_mul,hv,hv]) }
  exact ⟨b,fun x y eq ↦ fi ((hv x).symm.trans ((congrArg g eq).trans (hv y)))⟩

end Deck

section Resolution
open private locallyPathConnected_total from PathStabilizer
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- Every branch meets every point of the resolution fibre. This is not
surjectivity of the finite map to the base: it is simultaneous lifting to
the two maps out of the same modification. -/
theorem meet_branch (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    [IsProper p] {A : SchFT ℂ} (e : A.X ⟶ P.Y) [IsFinite e] [Etale e] (w : e ≫ P.π = A.π)
    (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (t : (e ≫ p).fromNormalization.An x.val) :
    ∃ z : A.ratPt, e.an w z = a.val ∧ (e ≫ p).toNormalization.pt z.val = t.val := by
  have := hp.projective
  have := IsQuasiProjective.isSeparated P.π
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have : IsSFT P.π := ⟨⟩
  let b : A ⟶ (⟨P.Y,P.π⟩ : SchFT ℂ) := ⟨e,w⟩
  let S := p.an hp.over ⁻¹' {x}
  have : LocallyPathConnectedSpace S := resolution_fibre_lpc p hp.over x
  have : ConnectedSpace S := isConnected_iff_connectedSpace.mp (connected_of_normal hp hd hn x)
  let L := b.finCovering_pt.covering.restrictPreimage S
  have := locallyPathConnected_total L
  obtain ⟨c,hc⟩ := lift_normalization (e ≫ p) x.val t
  let z : A.ratPt := ⟨c.val,by
    rw [← w,← hp.over,← Category.assoc,Scheme.pt.pt_comp,c.property]; exact x.property⟩
  let v : ↥(b.pt ⁻¹' S) := ⟨z,Subtype.ext c.property⟩
  obtain ⟨q,hq⟩ := component_onto L a (ConnectedComponents.mk v)
  have path : Joined q.val v := (connectedComponent_eq_iff_joined _ _).mp
    (ConnectedComponents.coe_eq_coe.mp hq)
  exact ⟨q.val.val,congrArg Subtype.val (show S.restrictPreimage b.pt q.val = a from q.property),
    ((joined_iff_same_branch hp hd e w x q.val v).mp path).trans hc⟩

/-- One cover on a whole resolution component. For every point of the
original base, every base point of the loops and **each** branch, the actual
permutation group identifies with the full stabilizer in the deck monoid.
In particular no prime-order operator on the cover has to be supplied. -/
theorem full_stabilizer (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e), Etale e ∧ ConnectedSpace A.X ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (t : (e ≫ p).fromNormalization.An x.val),
        let u := (e ≫ p).toNormalization
        ∃ D : germImage h (p.an hp.over ⁻¹' {x}) a →* End A.X, Function.Injective D ∧
          ∀ d, d ∈ range D ↔ d ≫ e = e ∧
            ∀ z : A.X.pt ℂ, u.pt z = t.val → u.pt (d.pt z) = t.val := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,w,hf,he,ca,reach,test⟩ := joint_fibre_detector hp hd hn h o
  refine ⟨A,e,hf,he,ca,reach,?_⟩
  intro x a t u
  obtain ⟨z,ez,uz⟩ := meet_branch hp hd hn e w x a t
  rcases a with ⟨y,hy⟩
  change p.an hp.over y = x at hy
  change e.an w z = y at ez
  subst x y
  obtain ⟨D,de,inj,orb⟩ := (test z).1
  refine ⟨D,fun k l eq ↦ inj (congrArg (fun d : End A.X ↦ d.pt z.val) eq),?_⟩
  intro d
  constructor
  · rintro ⟨k,rfl⟩
    have same := ((Set.ext_iff.mp orb _).mp (mem_range_self k)).2
    exact ⟨de k,preserve (e ≫ p) (D k) (by rw [← Category.assoc,de]) z.val t.val uz
      (same.trans uz)⟩
  · rintro ⟨be,pres⟩
    have eq : e.pt (d.pt z.val) = e.pt z.val := by rw [← Scheme.pt.pt_comp,be]
    obtain ⟨k,hk⟩ := (Set.ext_iff.mp orb (d.pt z.val)).mpr ⟨eq,(pres _ uz).trans uz.symm⟩
    exact ⟨k,deck_ext e (de k) be z.val hk⟩

/-- Zariski upper semicontinuity in the **subgroup** order. Every nearby
fibre group embeds in the specified central one. The open works for all
loop base points simultaneously, not only for those on a local section. -/
theorem specializes_to_subgroup (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) :
    ∃ U : X.Opens, x.val.support ∈ U ∧ ∀ y : π.An s₀, y.val.support ∈ U →
      ∀ (b : ↥(p.an hp.over ⁻¹' {y})) (a : ↥(p.an hp.over ⁻¹' {x})),
        ∃ φ : germImage h (p.an hp.over ⁻¹' {y}) b →* germImage h (p.an hp.over ⁻¹' {x}) a,
          Function.Injective φ := by
  have := hp.projective
  have := IsProjective.isProper p
  let := smooth_lpc P.π s₀
  have conn := connected_of_normal hp hd hn
  obtain ⟨_,_,proper,sur,_⟩ := analytic_resolution hp s₀ hd
  obtain ⟨o,ho⟩ := sur x
  obtain ⟨A,e,hf,he,ca,reach,stab⟩ := full_stabilizer hp hd hn h o
  obtain ⟨z₀⟩ := (reach o).mpr (Joined.refl _)
  let g := e ≫ p
  let u := g.toNormalization
  let r := g.fromNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  let J := {d : End A.X // d ≫ e = e}
  have : Finite J := finite_deck e z₀.val
  have dg (d : J) : d.val ≫ g = g := by unfold g; rw [← Category.assoc,d.property]
  choose T cl iffT using fun d : J ↦ coincidence u r d.val (by
    rw [g.toNormalization_fromNormalization]; exact dg d)
  obtain ⟨U,hxU,near⟩ := specialize g x.val T cl
  let B := (range e)ᶜ
  have cB : IsClosed B := e.isOpenMap.isOpen_range.isClosed_compl
  refine ⟨⟨(U : Set X) ∩ (p '' B)ᶜ,U.isOpen.inter (p.isClosedMap _ cB).isOpen_compl⟩,
    ⟨hxU,?_⟩,?_⟩
  · intro hx
    obtain ⟨b,hb,bad⟩ := (closed_image_pt p cB x.val).mp hx
    let v : P.π.An s₀ := ⟨b,by rw [← hp.over,Scheme.pt.pt_comp,hb]; exact x.property⟩
    have path : Joined o v := joined_over_component proper.isClosedMap conn
      (congrArg ConnectedComponents.mk (ho.trans (show p.an hp.over v = x from Subtype.ext hb).symm))
    obtain ⟨z⟩ := (reach v).mpr path
    exact bad ⟨z.val.support,(Scheme.pt.support_pt e z.val).symm.trans
      (congrArg Scheme.pt.support z.property)⟩
  intro y hy b a
  have by' : p.pt b.val.val = y.val := congrArg Subtype.val
    (show p.an hp.over b.val = y from b.property)
  have mem : b.val.val.support ∈ range e := by
    by_contra h'
    exact hy.2 ⟨_,h',(Scheme.pt.support_pt p b.val.val).symm.trans (congrArg Scheme.pt.support by')⟩
  obtain ⟨z,ez⟩ := (e.mem_range_an (Category.comp_id _) (s := b.val.val)
    (⟨b.val.val,Scheme.pt.pt_id b.val.val⟩ : (𝟙 P.Y : P.Y ⟶ P.Y).An b.val.val)).mpr mem
  have gz : g.pt z.val = y.val := by
    rw [Scheme.pt.pt_comp,show e.pt z.val = b.val.val from congrArg Subtype.val ez,by']
  obtain ⟨v,inc⟩ := near z.val (by rw [gz]; exact hy.1)
  let t : r.An y.val := ⟨u.pt z.val,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact gz⟩
  let s : r.An x.val := ⟨u.pt v.val,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact v.property⟩
  obtain ⟨D,di,ds⟩ := stab y b t
  obtain ⟨E,ei,es⟩ := stab x a s
  apply factor D E di ei
  intro d hd'
  obtain ⟨de,pres⟩ := (ds d).mp hd'
  let j : J := ⟨d,de⟩
  have same : u.pt (d.pt v.val) = u.pt v.val :=
    (iffT j _).mp (inc j ((iffT j _).mpr (pres _ rfl)))
  exact (es d).mpr ⟨de,preserve g d (dg j) v.val _ rfl same⟩

/-- Divisibility by any fixed integer (in particular any prime power) cuts
out a closed locus in the algebraic base. This statement is independent of
the point chosen to read off the monodromy. -/
theorem divisor_locus (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (m : ℕ) :
    ∃ Z : Set X, IsClosed Z ∧ ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})),
      x.val.support ∈ Z ↔ m ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) := by
  let B := {x : π.An s₀ | ∃ a : ↥(p.an hp.over ⁻¹' {x}),
    m ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a)}
  refine ⟨closure ((π.anSupport s₀) '' B),isClosed_closure,?_⟩
  intro x a
  refine ⟨fun hx ↦ ?_,fun d ↦ subset_closure (mem_image_of_mem _ (show x ∈ B from ⟨a,d⟩))⟩
  obtain ⟨U,mem,sub⟩ := specializes_to_subgroup hp hd hn h x
  obtain ⟨_,hu,y,⟨b,d⟩,rfl⟩ := mem_closure_iff.mp hx U U.isOpen mem
  obtain ⟨φ,inj⟩ := sub y hu b a
  exact d.trans (Subgroup.card_dvd_of_injective φ inj)

/-- A finite set of exceptional fibres controls the images on the entire
exceptional set. The opens and the control points are chosen *before* any
prime or numerical test. No assertion of computability of this set. -/
theorem finite_control (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ (U : π.An s₀ → X.Opens) (s : Finset (π.An s₀)),
      (∀ x ∈ s, x ∉ locus i π s₀ ∧ x.val.support ∈ U x) ∧
      (∀ y ∉ locus i π s₀, ∃ x ∈ s, y.val.support ∈ U x) ∧
      ∀ (x y : π.An s₀), y.val.support ∈ U x →
        ∀ (b : ↥(p.an hp.over ⁻¹' {y})) (a : ↥(p.an hp.over ⁻¹' {x})),
          ∃ φ : germImage h (p.an hp.over ⁻¹' {y}) b →* germImage h (p.an hp.over ⁻¹' {x}) a,
            Function.Injective φ := by
  classical
  choose U mem sub using specializes_to_subgroup hp hd hn h
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have : AlgebraicGeometry.IsNoetherian P.Y := .mk
  let B := {x : π.An s₀ // x ∉ locus i π s₀}
  let Z := p ⁻¹' range (fun x : B ↦ x.val.val.support)
  let O (x : B) := p ⁻¹' (U x.val : Set X)
  have op (x : B) : IsOpen (O x) := (U x.val).isOpen.preimage p.continuous
  have cov : Z ⊆ ⋃ x, O x := by
    rintro y ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨x,show p y ∈ U x.val by rw [← hx]; exact mem x.val⟩
  obtain ⟨t,ht⟩ := (TopologicalSpace.NoetherianSpace.isCompact Z).elim_finite_subcover O op cov
  refine ⟨U,t.image Subtype.val,?_,?_,sub⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨b.property,mem _⟩
  intro y hy
  obtain ⟨z,hz⟩ := (analytic_resolution hp s₀ hd).2.2.2.1 y
  have eq : p z.val.support = y.val.support := (Scheme.pt.support_pt p z.val).symm.trans
    (congrArg (fun v : π.An s₀ ↦ v.val.support) hz)
  obtain ⟨x,hx⟩ := mem_iUnion.mp (ht (show z.val.support ∈ Z from ⟨⟨y,hy⟩,eq.symm⟩))
  obtain ⟨tx,hit⟩ := mem_iUnion.mp hx
  exact ⟨x.val,Finset.mem_image.mpr ⟨x,tx,rfl⟩,eq ▸ (show p z.val.support ∈ U x.val from hit)⟩

/-- Cauchy's theorem in the *full* stabilizer, in both directions. One
connected cover works simultaneously for all primes, fibres and branches.
Every witness acts freely on the whole cover, not just over the branch. -/
theorem prime_actions (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e), Etale e ∧ ConnectedSpace A.X ∧
      Finite {d : End A.X // d ≫ e = e} ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (t : (e ≫ p).fromNormalization.An x.val)
        (n : ℕ), n.Prime →
        let u := (e ≫ p).toNormalization
        n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) ↔
          ∃ d : End A.X, d ≫ e = e ∧ orderOf d = n ∧ (∀ z : A.X.pt ℂ, d.pt z ≠ z) ∧
            ∀ z : A.X.pt ℂ, u.pt z = t.val → u.pt (d.pt z) = t.val := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨A,e,hf,he,ca,reach,stab⟩ := full_stabilizer hp hd hn h o
  obtain ⟨z⟩ := (reach o).mpr (Joined.refl _)
  have fd := finite_deck e z.val
  refine ⟨A,e,hf,he,ca,fd,reach,?_⟩
  intro x a t n pn u
  obtain ⟨D,inj,ds⟩ := stab x a t
  let H := germImage h (p.an hp.over ⁻¹' {x}) a
  have de (k : H) := (ds (D k)).mp (mem_range_self k)
  constructor
  · intro div
    have : Finite H := Finite.of_injective
      (fun k : H ↦ (⟨D k,(de k).1⟩ : {d : End A.X // d ≫ e = e}))
      (fun _ _ eq ↦ inj (congrArg Subtype.val eq))
    let := Fintype.ofFinite H
    let : Fact n.Prime := ⟨pn⟩
    obtain ⟨k,hk⟩ := exists_prime_orderOf_dvd_card n (G := H)
      (by rw [← Nat.card_eq_fintype_card]; exact div)
    have ord := (orderOf_injective D inj k).trans hk
    refine ⟨D k,(de k).1,ord,?_,(de k).2⟩
    intro v fix
    exact pn.ne_one (ord.symm.trans (by rw [deck_eq_one_of_fixed e _ (de k).1 v fix,orderOf_one]))
  rintro ⟨d,be,ord,_,pres⟩
  obtain ⟨k,rfl⟩ := (ds d).mpr ⟨be,pres⟩
  rw [← ord,orderOf_injective D inj]
  exact orderOf_dvd_natCard k

private theorem card_one (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) :
    Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) = 1 ↔ HasLocalLift M period x := by
  rw [← singleValued_iff_localLift hp hd hn h a,singleValued_iff hp h x a,
    Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨_,he⟩ k ↦ (he k).trans (he 1).symm,fun he ↦ ⟨1,he⟩⟩

/-- A single evaluation suffices, not a universal test on the branch. -/
private theorem point_test (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (x : π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e) (z : (e ≫ p).An x.val),
      Etale e ∧ ConnectedSpace A.X ∧ Finite {d : End A.X // d ≫ e = e} ∧
      ∀ (a : ↥(p.an hp.over ⁻¹' {x})) (n : ℕ), n.Prime →
        let u := (e ≫ p).toNormalization
        n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) ↔
          ∃ d : {d : End A.X // d ≫ e = e}, orderOf d.val = n ∧ u.pt (d.val.pt z.val) = u.pt z.val := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨o,ho⟩ := (analytic_resolution hp s₀ hd).2.2.2.1 x
  obtain ⟨A,e,hf,he,ca,fd,reach,test⟩ := prime_actions hp hd hn h o
  obtain ⟨v⟩ := (reach o).mpr (Joined.refl _)
  let g := e ≫ p
  let z : g.An x.val := ⟨v.val,by rw [Scheme.pt.pt_comp,v.property]; exact congrArg Subtype.val ho⟩
  let t : g.fromNormalization.An x.val := ⟨g.toNormalization.pt z.val,by
    rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact z.property⟩
  refine ⟨A,e,hf,z,he,ca,fd,?_⟩
  intro a n pn u
  refine Iff.trans (test x a t n pn) ?_
  constructor
  · rintro ⟨d,de,ord,_,pres⟩
    exact ⟨⟨d,de⟩,ord,pres _ rfl⟩
  rintro ⟨⟨d,de⟩,ord,eq⟩
  refine ⟨d,de,ord,?_,preserve g d (by unfold g; rw [← Category.assoc,de]) z.val t.val rfl eq⟩
  intro w fix
  change orderOf d = n at ord
  exact pn.ne_one (ord.symm.trans (by rw [deck_eq_one_of_fixed e d de w fix,orderOf_one]))

/-- A finite list of scheme points and finite deck sets determines **all**
prime divisors on each member of an open cover of the exceptional set,
and tests simultaneous local lifting by point equalities on normalizations.
The choices of the opens, the covers and the points all precede `n`.
Neither effective extraction nor a global single-valued lift is asserted. -/
theorem finite_prime_test (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (s : Finset (π.An s₀)) (W : ↥s → X.Opens) (A : ↥s → SchFT ℂ)
      (e : ∀ j, (A j).X ⟶ P.Y)
      (hf : ∀ j, IsFinite (e j)) (z : ∀ j, (e j ≫ p).An j.val.val),
      (∀ y ∉ locus i π s₀, ∃ j : ↥s, y.val.support ∈ W j) ∧
      (∀ j, j.val ∉ locus i π s₀ ∧ j.val.val.support ∈ W j ∧ Etale (e j) ∧
        ConnectedSpace (A j).X ∧ Finite {d : End (A j).X // d ≫ e j = e j} ∧
        ∀ n : ℕ, n.Prime →
          letI := hf j
          let u := (e j ≫ p).toNormalization
          (∃ (y : π.An s₀) (b : ↥(p.an hp.over ⁻¹' {y})), y.val.support ∈ W j ∧
            n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)) ↔
          ∃ d : {d : End (A j).X // d ≫ e j = e j},
            orderOf d.val = n ∧ u.pt (d.val.pt (z j).val) = u.pt (z j).val) ∧
      (∀ n : ℕ, n.Prime →
        ((∃ (y : π.An s₀) (b : ↥(p.an hp.over ⁻¹' {y})),
            n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)) ↔
          ∃ j : ↥s, letI := hf j
                    let u := (e j ≫ p).toNormalization
                    ∃ d : {d : End (A j).X // d ≫ e j = e j},
                      orderOf d.val = n ∧ u.pt (d.val.pt (z j).val) = u.pt (z j).val)) ∧
      ((∀ y, HasLocalLift M period y) ↔ ∀ j : ↥s,
        letI := hf j
        let u := (e j ≫ p).toNormalization
        ∀ d : {d : End (A j).X // d ≫ e j = e j}, (orderOf d.val).Prime →
          u.pt (d.val.pt (z j).val) ≠ u.pt (z j).val) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨U,s,mem,cov,sub⟩ := finite_control hp hd hn h
  choose A e hf z data using fun j : ↥s ↦ point_test hp hd hn h j.val
  have sur := (analytic_resolution hp s₀ hd).2.2.2.1
  have localHits (j : ↥s) (n : ℕ) (pn : n.Prime) :
      letI := hf j
      let u := (e j ≫ p).toNormalization
      (∃ (y : π.An s₀) (b : ↥(p.an hp.over ⁻¹' {y})), y.val.support ∈ U j.val ∧
        n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)) ↔
      ∃ d : {d : End (A j).X // d ≫ e j = e j},
        orderOf d.val = n ∧ u.pt (d.val.pt (z j).val) = u.pt (z j).val := by
    obtain ⟨v,hv⟩ := sur j.val
    let a : ↥(p.an hp.over ⁻¹' {j.val}) := ⟨v,hv⟩
    refine Iff.trans ?_ ((data j).2.2.2 a n pn)
    constructor
    · rintro ⟨y,b,hy,div⟩
      obtain ⟨φ,inj⟩ := sub j.val y hy b a
      exact div.trans (Subgroup.card_dvd_of_injective φ inj)
    exact fun div ↦ ⟨j.val,a,(mem _ j.property).2,div⟩
  have hits (n : ℕ) (pn : n.Prime) :
      (∃ (y : π.An s₀) (b : ↥(p.an hp.over ⁻¹' {y})),
        n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)) ↔
      ∃ j : ↥s, letI := hf j
                let u := (e j ≫ p).toNormalization
                ∃ d : {d : End (A j).X // d ≫ e j = e j},
                  orderOf d.val = n ∧ u.pt (d.val.pt (z j).val) = u.pt (z j).val := by
    constructor
    · rintro ⟨y,b,div⟩
      have bad : y ∉ locus i π s₀ := by
        intro hy
        obtain ⟨_,inc,lift⟩ := lift_locus hp hd hn h
        rw [(card_one hp hd hn h y b).mpr ((lift y).mp (inc hy))] at div
        exact pn.not_dvd_one div
      obtain ⟨x,hx,hy⟩ := cov y bad
      exact ⟨⟨x,hx⟩,(localHits ⟨x,hx⟩ n pn).mp ⟨y,b,hy,div⟩⟩
    rintro ⟨j,hj⟩
    obtain ⟨y,b,_,div⟩ := (localHits j n pn).mpr hj
    exact ⟨y,b,div⟩
  refine ⟨s,fun j ↦ U j.val,A,e,hf,z,?_,fun j ↦ ⟨(mem _ j.property).1,(mem _ j.property).2,
    (data j).1,(data j).2.1,(data j).2.2.1,localHits j⟩,hits,?_,?_⟩
  · intro y bad
    obtain ⟨x,hx,hy⟩ := cov y bad
    exact ⟨⟨x,hx⟩,hy⟩
  · intro lifts j u d pn eq
    obtain ⟨y,b,div⟩ := (hits _ pn).mpr ⟨j,d,rfl,eq⟩
    rw [(card_one hp hd hn h y b).mpr (lifts y)] at div
    exact pn.not_dvd_one div
  intro avoid y
  obtain ⟨v,hv⟩ := sur y
  apply (card_one hp hd hn h y ⟨v,hv⟩).mp
  by_contra ne
  obtain ⟨n,pn,div⟩ := Nat.exists_prime_and_dvd ne
  obtain ⟨j,d,ord,eq⟩ := (hits n pn).mp ⟨y,⟨v,hv⟩,div⟩
  exact avoid j d (ord.symm ▸ pn) eq

open KltPrime
open private normalization_generic from SixKltGerm

/-- For each prime in the image and **every** branch of the same detector,
there is a singular fixed centre. Its projection is in the closure of the
locus of that very prime. If the fibre embedding dimension is smaller than
the codimension of the branch point, even deleting the original base point
leaves this prime visible in every Zariski neighbourhood. No punctured-open
hypothesis on the resolution is imposed. -/
theorem prime_centres (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (o : P.π.An s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (A : SchFT ℂ) (e : A.X ⟶ P.Y) (_ : IsFinite e), Etale e ∧ ConnectedSpace A.X ∧
      (∀ y : P.π.An s₀, Nonempty (e.An y.val) ↔ Joined o y) ∧
      ∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (t : (e ≫ p).fromNormalization.An x.val)
        (n : ℕ), n.Prime → n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) →
        let g := e ≫ p
        let r := g.fromNormalization
        let B := {y : π.An s₀ | ∀ b : ↥(p.an hp.over ⁻¹' {y}),
          n ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {y}) b)}
        ∃ (d : End A.X) (D : End g.normalization), d ≫ e = e ∧ orderOf d = n ∧
          (∀ z : A.X.pt ℂ, d.pt z ≠ z) ∧ g.toNormalization ≫ D = d ≫ g.toNormalization ∧
          D ≫ r = r ∧ orderOf D = n ∧ D.pt t.val = t.val ∧
          (∃ (K : Type) (_ : Field K) (w : g.normalization.pt K), D.pt w = w ∧
            w.support ⤳ t.val.support ∧ ¬ IsRegularLocalRing (g.normalization.Os w.support) ∧
            1 < Order.coheight w.support ∧ Order.coheight w.support ≤ fibreEDim (r.mapOs t.val.support) ∧
            r w.support ∈ closure ((π.anSupport s₀) '' B)) ∧
          (fibreEDim (r.mapOs t.val.support) < Order.coheight t.val.support →
            ∀ U : X.Opens, x.val.support ∈ U → ∃ y ∈ B, y.val.support ∈ U ∧
              y.val.support ≠ x.val.support) := by
  have := hp.projective
  have := IsProjective.isProper p
  have := IsQuasiProjective.isSeparated P.π
  obtain ⟨A,e,hf,he,ca,_,reach,test⟩ := prime_actions hp hd hn h o
  refine ⟨A,e,hf,he,ca,reach,?_⟩
  intro x a t n pn div g r B
  let u := g.toNormalization
  have : Smooth (g ≫ π) := by unfold g; rw [Category.assoc,hp.over]; infer_instance
  have : IsFinite r := Positive.Whole.nf_fromNormalization g π
  have : IsLocallyNoetherian g.normalization := LocallyOfFiniteType.isLocallyNoetherian (r ≫ π)
  obtain ⟨d,de,ord,free,pres⟩ := (test x a t n pn).mp div
  let : Fact n.Prime := ⟨pn⟩
  obtain ⟨D,comm,base,pow⟩ := descend_power g d (by unfold g; rw [← Category.assoc,de]) n
    (orderOf_eq_prime_iff.mp ord).1
  obtain ⟨z,hz⟩ := lift_normalization g x.val t
  have fix : D.pt t.val = t.val := by
    rw [← hz,← Scheme.pt.pt_comp,comm,Scheme.pt.pt_comp]
    exact (pres _ hz).trans hz.symm
  have ordD : orderOf D = n := by
    refine orderOf_eq_prime_iff.mpr ⟨pow,?_⟩
    intro one
    let b : (e ≫ P.π).An s₀ := ⟨z.val,by
      rw [← hp.over,← Category.assoc,Scheme.pt.pt_comp,z.property,x.property]⟩
    have dense := (analytic_resolution hp s₀ hd).2.2.2.2.2
    obtain ⟨_,hy,y,_,rfl⟩ := dense.inter_nhds_nonempty
      ((e.isOpenMap_an (s := s₀) (π' := P.π) rfl).image_mem_nhds (univ_mem (f := 𝓝 b)))
    apply free y.val
    symm
    apply normalization_generic hp e hy
    change u.pt y.val = u.pt (d.pt y.val)
    rw [← Scheme.pt.pt_comp,← comm,one,End.one_def,Category.comp_id]
  have pt : (r ≫ π).pt t.val = s₀ := by rw [Scheme.pt.pt_comp,t.property,x.property]
  have ht : t.val.hom ≫ r ≫ π = 𝟙 (Sp ℂ) := (congrArg Scheme.pt.hom pt).trans Sp.map_id
  obtain ⟨K,_,w,hw,spec,cod⟩ := fixed_generalization π r D base t.val ht fix
  have sing : ¬ IsRegularLocalRing (g.normalization.Os w.support) := by
    intro reg
    obtain ⟨b,_,hb⟩ := fixed_of_regular_generalization hp hd e d D comm base pn pow t.val ht
      w hw spec reg
    exact free b hb
  have high : 1 < Order.coheight w.support := by
    by_contra! low
    obtain ⟨_,_⟩ := normal_of_proper_smooth π g w.support
    exact sing ((r ≫ π).smoothAt_codimOne w.support low).isRegularLocalRing
  have spread (U : Set X) (ho : IsOpen U) (hu : r w.support ∈ U) :
      ∃ y ∈ B, y.val.support ∈ U := by
    obtain ⟨v,hv,dv,mem⟩ := complex_fixed_in_open (r ≫ π) D w hw
      ⟨r ⁻¹' U,ho.preimage r.continuous⟩ hu
    let y : π.An s₀ := ⟨r.pt v,Scheme.pt.ext (hv.trans Sp.map_id.symm)⟩
    refine ⟨y,?_,by change (r.pt v).support ∈ U; rw [Scheme.pt.support_pt]; exact mem⟩
    intro b
    refine (test y b ⟨v,rfl⟩ n pn).mpr ⟨d,de,ord,free,?_⟩
    intro l hl
    change u.pt (d.pt l) = v
    rw [← Scheme.pt.pt_comp,← comm,Scheme.pt.pt_comp,show u.pt l = v from hl,dv]
  refine ⟨d,D,de,ord,free,comm,base,ordD,fix,⟨K,_,w,hw,spec,sing,high,cod,?_⟩,?_⟩
  · apply mem_closure_iff.mpr
    intro U ho hu
    obtain ⟨y,hy,mem⟩ := spread U ho hu
    exact ⟨_,mem,mem_image_of_mem _ hy⟩
  intro small U hx
  have rt : r t.val.support = x.val.support := congrArg Scheme.pt.support t.property
  have sp : r w.support ⤳ x.val.support := rt ▸ spec.map r.continuous
  have away : r w.support ∉ closure {x.val.support} := by
    intro same
    have eq := (sp.antisymm (specializes_iff_mem_closure.mpr same)).eq
    have wt := (r.isDiscrete_preimage_singleton (r t.val.support)).eq_of_specializes spec
      (eq.trans rt.symm) rfl
    exact small.not_ge (wt ▸ cod)
  obtain ⟨y,hy,mem,ne⟩ := spread ((U : Set X) ∩ (closure {x.val.support})ᶜ)
    (U.isOpen.inter isClosed_closure.isOpen_compl) ⟨sp.mem_open U.isOpen hx,away⟩
  exact ⟨y,hy,mem,fun eq ↦ ne (subset_closure eq)⟩

end Resolution

#print axioms meet_branch
#print axioms full_stabilizer
#print axioms specializes_to_subgroup
#print axioms divisor_locus
#print axioms finite_control
#print axioms prime_actions
#print axioms finite_prime_test
#print axioms prime_centres

end Positive.TheoremSix.KltFibrePrime
