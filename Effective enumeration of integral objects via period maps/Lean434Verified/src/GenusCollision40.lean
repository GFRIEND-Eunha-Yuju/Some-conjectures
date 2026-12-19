import GenusKltDescent40
import GenusCrossing40

/-! §6.1. Prime-labelled collision centres.  The cover is chosen before the
point and the prime.  The union is exactly the bad locus on complex points;
the result does not identify a quasi-étale map with an étale one. -/
noncomputable section
open Set Topology Filter AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Transcendence.Curves
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry
open Q478.Res Q478.Res.Glue Q478.Res.LiftGerm Q478.Cover
open Positive.PathGeneration Positive.PathGeneration.LocalSystem
open Positive.ResolutionGerms Positive.ResolutionAnalytic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 7200
set_option synthInstance.maxHeartbeats 600000
namespace Positive.TheoremSix.KltDescent
open KltGerm KltTransport KltFibre KltTopology KltLocalFixed KltFibrePrime KltPrime
open private card_one from SixKltFibrePrime
open private preserve from SixKltTransport
local notation "s₀" => Sp.pt (RingHom.id ℂ)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} [LocallyOfFiniteType π]
    {i : I ⟶ X} [IsOpenImmersion i] {P : Resolution.Model (i ≫ π)} {p : P.Y ⟶ X}
    {period : π.An s₀ → Set (Fil V)}

/-- The lower bound holds even for an arbitrary nonidentity deck map,
not necessarily of prime order. -/
theorem branch_edim_of_collision (hp : P.Resolves i π p) (hn : nnNormal X)
    {A : Scheme.{0}} (e : A ⟶ P.Y) [IsFinite e] [Etale e] [ConnectedSpace A]
    (d : End A) (de : d ≫ e = e) (ne : d ≠ 1) (z : A.pt ℂ)
    (hz : ((e ≫ p) ≫ π).pt z = s₀) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    let g := e ≫ p
    let u := g.toNormalization
    u.pt (d.pt z) = u.pt z → 1 < fibreEDim (g.fromNormalization.mapOs (u.pt z).support) := by
  have := hp.projective
  have := IsProjective.isProper p
  intro g u hit
  obtain ⟨Z,_,cod,_,bound⟩ := collision_centres hp hn e d de ne
  obtain ⟨q,_,hq,hq'⟩ := bound z hz hit
  have hq'' := (cod q (hq (subset_closure (mem_singleton q)))).trans_le hq'
  exact_mod_cast hq''

/-- For the simultaneous finite test one can discard every detector with
branch fibre of embedding dimension zero or one, *before* computing any
prime orders.  The omitted tests do not become additional assumptions. -/
theorem reduced_prime_test (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    letI : IsProper p := @IsProjective.isProper _ _ p hp.projective
    ∃ (s : Finset (π.An s₀)) (A : ↥s → SchFT ℂ) (e : ∀ j, (A j).X ⟶ P.Y)
      (hf : ∀ j, IsFinite (e j)) (z : ∀ j, (e j ≫ p).An j.val.val),
      (∀ j, j.val ∉ locus i π s₀ ∧ Etale (e j) ∧ ConnectedSpace (A j).X ∧
        Finite {d : End (A j).X // d ≫ e j = e j}) ∧
      ((∀ y, HasLocalLift M period y) ↔ ∀ j : ↥s,
        letI := hf j
        let g := e j ≫ p
        let u := g.toNormalization
        1 < fibreEDim (g.fromNormalization.mapOs (u.pt (z j).val).support) →
        ∀ d : {d : End (A j).X // d ≫ e j = e j}, (orderOf d.val).Prime →
          u.pt (d.val.pt (z j).val) ≠ u.pt (z j).val) := by
  have := hp.projective
  have := IsProjective.isProper p
  obtain ⟨s,_,A,e,hf,z,_,data,_,test⟩ := finite_prime_test hp hd hn h
  refine ⟨s,A,e,hf,z,fun j ↦ ⟨(data j).1,(data j).2.2.1,(data j).2.2.2.1,
    (data j).2.2.2.2.1⟩,fun a j _ d pn ↦ test.mp a j d pn,?_⟩
  intro avoid
  apply test.mpr
  intro j u d pn hit
  have := hf j
  have := (data j).2.2.1
  have := (data j).2.2.2.1
  have ne : d.val ≠ 1 := fun eq ↦ pn.ne_one (by rw [eq,orderOf_one])
  have hz : ((e j ≫ p) ≫ π).pt (z j).val = s₀ := by
    rw [Scheme.pt.pt_comp,(z j).property]; exact j.val.property
  exact avoid j (branch_edim_of_collision hp hn (e j) _ d.property ne _ hz hit) d pn hit

/-- A finite collection of prime-labelled **closed** sets describes all
fibre images pointwise.  Neither the prime nor the point is fixed when the
collection is chosen. Each set is the full collision locus of one specified
prime-order deck map, not the closure of a set of chosen sample points. -/
theorem prime_collision_loci (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ (J : Type) (_ : Finite J) (n : J → ℕ) (C : J → Set X),
      (∀ j, (n j).Prime ∧ IsClosed (C j) ∧ ∀ q ∈ C j, 1 < Order.coheight q) ∧
      (∀ (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (l : ℕ), l.Prime →
        (l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) ↔
          ∃ j, n j = l ∧ x.val.support ∈ C j)) ∧
      (∀ x : π.An s₀, ¬ HasLocalLift M period x ↔ x.val.support ∈ ⋃ j, C j) := by
  classical
  have := hp.projective
  have := IsProjective.isProper p
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have := LocallyOfFiniteType.isLocallyNoetherian P.π
  have : AlgebraicGeometry.IsNoetherian P.Y := .mk
  choose A e hf he ca fd reach test using fun o : P.π.An s₀ ↦ prime_actions hp hd hn h o
  let O := fun o : P.π.An s₀ ↦ range (e o)
  have cover : range (fun y : P.π.An s₀ ↦ y.val.support) ⊆ ⋃ o, O o := by
    rintro _ ⟨o,rfl⟩
    obtain ⟨z⟩ := (reach o o).mpr (Joined.refl _)
    exact mem_iUnion.mpr ⟨o,z.val.support,(Scheme.pt.support_pt (e o) z.val).symm.trans
      (congrArg Scheme.pt.support z.property)⟩
  obtain ⟨s,hs⟩ := (TopologicalSpace.NoetherianSpace.isCompact _).elim_finite_subcover O
    (fun o ↦ (e o).isOpenMap.isOpen_range) cover
  let D := fun o : ↥s ↦ {d : End (A o.val).X // d ≫ e o.val = e o.val}
  let J := Σ o : ↥s, {d : D o // (orderOf d.val).Prime}
  have : ∀ o : ↥s, Finite (D o) := fun o ↦ fd o.val
  have : Finite J := by unfold J; infer_instance
  let n := fun j : J ↦ orderOf j.2.val.val
  have ne (j : J) : j.2.val.val ≠ 1 := fun eq ↦ j.2.property.ne_one (by rw [eq,orderOf_one])
  choose C cl cod hit _ using fun j : J ↦ collision_centres hp hn (e j.1.val) _ j.2.val.property (ne j)
  have eqv (x : π.An s₀) (a : ↥(p.an hp.over ⁻¹' {x})) (l : ℕ) (pl : l.Prime) :
      l ∣ Nat.card (germImage h (p.an hp.over ⁻¹' {x}) a) ↔
        ∃ j : J, n j = l ∧ x.val.support ∈ C j := by
    constructor
    · intro div
      obtain ⟨o,ho,mem⟩ := mem_iUnion₂.mp (hs (mem_range_self a.val))
      obtain ⟨z,ez⟩ := ((e o).mem_range_an (Category.comp_id _) (s := a.val.val)
        (⟨a.val.val,Scheme.pt.pt_id a.val.val⟩ : (𝟙 P.Y : P.Y ⟶ P.Y).An a.val.val)).mpr mem
      let g := e o ≫ p
      have gz : g.pt z.val = x.val := by
        rw [Scheme.pt.pt_comp,show (e o).pt z.val = a.val.val from congrArg Subtype.val ez]
        exact congrArg Subtype.val (show p.an hp.over a.val = x from a.property)
      let t : g.fromNormalization.An x.val := ⟨g.toNormalization.pt z.val,by
        rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact gz⟩
      obtain ⟨d,de,ord,_,same⟩ := (test o x a t l pl).mp div
      let j : J := ⟨⟨o,ho⟩,⟨d,de⟩,ord.symm ▸ pl⟩
      exact ⟨j,ord,(hit j x.val).mpr ⟨z.val,gz,same z.val rfl⟩⟩
    rintro ⟨j,rfl,hj⟩
    obtain ⟨z,gz,eq⟩ := (hit j x.val).mp hj
    let g := e j.1.val ≫ p
    let t : g.fromNormalization.An x.val := ⟨g.toNormalization.pt z,by
      rw [← Scheme.pt.pt_comp,g.toNormalization_fromNormalization]; exact gz⟩
    refine (test j.1.val x a t _ pl).mpr ⟨_,j.2.val.property,rfl,?_,?_⟩
    · exact fun w fix ↦ ne j (deck_eq_one_of_fixed _ _ j.2.val.property w fix)
    exact preserve g _ (by unfold g; rw [← Category.assoc,j.2.val.property]) z t.val rfl eq
  refine ⟨J,inferInstance,n,C,fun j ↦ ⟨j.2.property,cl j,cod j⟩,eqv,?_⟩
  intro x
  obtain ⟨v,hv⟩ := (analytic_resolution hp s₀ hd).2.2.2.1 x
  let a : ↥(p.an hp.over ⁻¹' {x}) := ⟨v,hv⟩
  rw [← card_one hp hd hn h x a,mem_iUnion]
  constructor
  · intro bad
    obtain ⟨l,pl,div⟩ := Nat.exists_prime_and_dvd bad
    obtain ⟨j,_,hj⟩ := (eqv x a l pl).mp div
    exact ⟨j,hj⟩
  rintro ⟨j,hj⟩ one
  have div := (eqv x a (n j) j.2.property).mpr ⟨j,rfl,hj⟩
  rw [one] at div
  exact j.2.property.not_dvd_one div

/-- The complement of the intrinsic lifting locus can be chosen of
codimension at least two on a normal base. No condition on the size of the
complement of the original open is needed. -/
theorem bad_support (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) :
    ∃ Z : Set X, IsClosed Z ∧ (∀ q ∈ Z, 1 < Order.coheight q) ∧
      ∀ x : π.An s₀, ¬ HasLocalLift M period x ↔ x.val.support ∈ Z := by
  obtain ⟨J,_,n,C,data,_,eq⟩ := prime_collision_loci hp hd hn h
  refine ⟨⋃ j, C j,isClosed_iUnion_of_finite (fun j ↦ (data j).2.1),?_,eq⟩
  intro q hq
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  exact (data j).2.2 q hj

/-- For a normal surface, failure of descent is supported on finitely many
complex points, whether or not the given resolution is small. -/
theorem finite_bad_surface (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (dim : topologicalKrullDim X ≤ 2) :
    {x : π.An s₀ | ¬ HasLocalLift M period x}.Finite := by
  have := hp.projective
  have := IsProjective.isProper p
  have : QuasiCompact P.π := IsQuasiProjective.quasiCompact
  have := QuasiCompact.compactSpace_of_compactSpace P.π
  have ran : Set.range i ⊆ Set.range p := by
    rintro _ ⟨z,rfl⟩
    exact ⟨P.j z,congrArg (fun l : I ⟶ X ↦ l z) hp.comm⟩
  have sur : Function.Surjective p := fun x ↦ closure_minimal ran p.isClosedMap.isClosed_range (hd x)
  have := sur.compactSpace p.continuous
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have : AlgebraicGeometry.IsNoetherian X := .mk
  obtain ⟨Z,cl,cod,eq⟩ := bad_support hp hd hn h
  have fin := Positive.Active.Deng.finite_surface_codim dim cl cod
  have inj : Function.Injective (fun x : π.An s₀ ↦ x.val.support) :=
    fun x y hxy ↦ Subtype.ext (Scheme.pt.rational_ext π x.property y.property hxy)
  exact (fin.preimage inj.injOn).subset fun x hx ↦ (eq x).mp hx

/-- A normal base of dimension at most one needs no monodromy comparison. -/
theorem lift_normal_curve (hp : P.Resolves i π p) (hd : DenseRange i) (hn : nnNormal X)
    (h : LocalLifts M (period ∘ p.an hp.over)) (dim : topologicalKrullDim X ≤ 1) :
    ∀ x, HasLocalLift M period x := by
  obtain ⟨Z,_,cod,eq⟩ := bad_support hp hd hn h
  intro x
  by_contra bad
  refine (cod _ ((eq x).mp bad)).not_ge ?_
  exact WithBot.coe_le_coe.mp ((Scheme.coheight_le_dim x.val.support).trans (by simpa using dim))

end Positive.TheoremSix.KltDescent
end
