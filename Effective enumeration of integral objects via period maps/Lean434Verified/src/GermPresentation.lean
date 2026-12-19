import HorizontalPull

/-!
# The analytic open cover in Definition 1.2

Representatives are defined on open subtypes. The Griffiths condition is tested
on the germ in one coordinate system at each smooth point of each reduced
branch. Equality of orbits is imposed for every choice of charts at the ends
of every arrow, including identity arrows. No topology on the orbit space is used.
-/

noncomputable section
open Filter Set Topology AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Positive Positive.HodgeAdapter Q478.Hodge.HodgeGrading
open Scheme.IdealSheafData
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

namespace Positive.PathGeneration

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {Y : SchFT ℂ}

/-- Griffiths transversality for an open-subtype representative. Only the
values of the coordinate expression `F` near the centre are prescribed. -/
def BranchTransverse (A : Set Y.ratPt) (q : A → Flag M) : Prop :=
  ∀ Z : TopologicalSpace.Closeds Y.X, (Z : Set Y.X) ∈ irreducibleComponents Y.X →
    let i := (vanishingIdeal Z).subschemeι
    let j := i.an (π' := Y.π) (s := Sp.pt (.id ℂ)) rfl
    ∀ y : (i ≫ Y.π).An (Sp.pt (.id ℂ)), j y ∈ A → (i ≫ Y.π).SmoothAt y.val.support →
      ∃ (n : ℕ) (c : Chart ((i ≫ Y.π).An (Sp.pt (.id ℂ))) (Cn n)) (F : Cn n → Flag M),
        y ∈ c.source ∧
        (∀ᶠ w in 𝓝 (c y), ∃ hw : j (c.symm w) ∈ A, F w = q ⟨j (c.symm w), hw⟩) ∧
        HorizontalAt (fun w ↦ (F w).fil) (c y)

/-- A holomorphic flag germ has the required local analytic projections.
Consequently testing all section derivatives is equivalent to `Horizontal`. -/
theorem horizontal_iff_griffiths {n : ℕ} {F : Cn n → Flag M} {a : Cn n} (hf : HolAt F a) :
    Horizontal (fun w ↦ (F w).fil) a ↔ HorizontalAt (fun w ↦ (F w).fil) a := by
  have hood := (F a).hood_mem_nhds
  have hp := HorizontalDescent.projectedAt_of_chart (F := F)
    (hf.continuousAt.eventually hood) (analyticAt_flag_chart hf (mem_of_mem_nhds hood))
  exact ⟨hp.all_sections (F a).pos.anti, hp.horizontal⟩

/-- Passing between an open representative and the totalization used for
pullbacks preserves exactly the first-order branch test, for any centre. -/
theorem LiftGerm.branchHorizontal_iff {x : Y.ratPt} (L : LiftGerm (Flag M) x) :
    L.BranchHorizontal ↔ BranchTransverse (Y := Y) L.dom L.val := by
  constructor
  · intro hh Z hZ i j y hy hs
    obtain ⟨n, c, hc, ht⟩ := hh Z hZ y hy hs
    have hφ : HolAt (j ∘ c.symm) (c y) :=
      (i.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hm : (j ∘ c.symm) (c y) ∈ L.dom := by
      rw [Function.comp_apply, c.left_inv hc]
      exact hy
    refine ⟨n, c, L.extend ∘ j ∘ c.symm, hc, ?_,
      (horizontal_iff_griffiths ((L.hol_extend hm).comp hφ)).mp ht⟩
    filter_upwards [hφ.continuousAt.eventually (L.isOpen.eventually_mem hm)] with w hw
    exact ⟨hw, L.extend_eq hw⟩
  · intro hh Z hZ i j y hy hs
    obtain ⟨n, c, F, hc, hF, ht⟩ := hh Z hZ y hy hs
    have hφ : HolAt (j ∘ c.symm) (c y) :=
      (i.regAt_an rfl _).comp (c.symm_regAt (c.map_source hc))
    have hm : (j ∘ c.symm) (c y) ∈ L.dom := by
      rw [Function.comp_apply, c.left_inv hc]
      exact hy
    have he : L.extend ∘ j ∘ c.symm =ᶠ[𝓝 (c y)] F := by
      filter_upwards [hF] with w hw
      obtain ⟨hw, heq⟩ := hw
      exact (L.extend_eq hw).trans heq.symm
    have hf : HolAt F (c y) := ((L.hol_extend hm).comp hφ).congr he
    refine ⟨n, c, hc, ((horizontal_iff_griffiths hf).mpr ht).congr ?_⟩
    exact he.symm.fun_comp (fun t : Flag M ↦ t.fil)

/-- Pointwise isolation on the open subtype is precisely discreteness of
its fibres. This does not require local injectivity at ramification points. -/
theorem discrete_fibres_iff_isolated {X P : Type*} [TopologicalSpace X] (q : X → P) :
    (∀ p, IsDiscrete (q ⁻¹' {p})) ↔ ∀ x, ∀ᶠ y in 𝓝 x, q y = q x → y = x := by
  constructor
  · intro hd x
    obtain ⟨U, ho, he⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp (hd (q x)) x rfl
    have hx : x ∈ U := (show x ∈ U ∩ q ⁻¹' {q x} by rw [he]; exact rfl).1
    filter_upwards [ho.eventually_mem hx] with y hy e
    exact show y ∈ ({x} : Set X) from he ▸ (show y ∈ U ∩ q ⁻¹' {q x} from ⟨hy, e⟩)
  · intro hi p
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    obtain ⟨U, hsub, ho, hu⟩ := mem_nhds_iff.mp (hi x)
    refine ⟨U, ho, Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hu, hx⟩)⟩
    rintro y ⟨hy, he⟩
    exact hsub hy ((show q y = p from he).trans (show q x = p from hx).symm)

namespace ComplexAtlas
open OAI.NumberTheory.Transcendence.Geo
variable {S : Scheme.{0}} {D : Atlas S} (J : ComplexAtlas D)
  {G : Type} [Group G] [MulAction G (Flag M)] {ι : Type*}

/-- Equality of actual orbit sets, for arbitrary charts over the ends of an arrow. -/
def ArrowOrbits (G : Type) [Group G] [MulAction G (Flag M)]
    (A : ι → Set J.obj.ratPt) (q : ∀ i, A i → Flag M) : Prop :=
  ∀ i j (r : J.arr.ratPt) (hi : J.source r ∈ A i) (hj : J.target r ∈ A j),
    MulAction.orbit G (q i ⟨J.source r, hi⟩) = MulAction.orbit G (q j ⟨J.target r, hj⟩)

omit [FiniteDimensional ℂ V] in
/-- The identity arrows recover compatibility on every overlap. -/
theorem ArrowOrbits.overlap {A : ι → Set J.obj.ratPt} {q : ∀ i, A i → Flag M}
    (h : J.ArrowOrbits G A q) (i j : ι) {x : J.obj.ratPt} (hi : x ∈ A i) (hj : x ∈ A j) :
    MulAction.orbit G (q i ⟨x, hi⟩) = MulAction.orbit G (q j ⟨x, hj⟩) := by
  have he := h i j (J.identityPt x)
  rw [J.es, J.et] at he
  exact he hi hj

omit [FiniteDimensional ℂ V] in
/-- Equivalently one may give equality in the set-theoretic orbit quotient. -/
theorem arrowOrbits_iff_quotient {A : ι → Set J.obj.ratPt} {q : ∀ i, A i → Flag M} :
    J.ArrowOrbits G A q ↔ ∀ i j (r : J.arr.ratPt) (hi : J.source r ∈ A i)
      (hj : J.target r ∈ A j),
      Quotient.mk (MulAction.orbitRel G (Flag M)) (q i ⟨J.source r, hi⟩) =
      Quotient.mk _ (q j ⟨J.target r, hj⟩) := by
  simp only [ArrowOrbits, Quotient.eq, MulAction.orbitRel_apply, MulAction.orbit_eq_iff]

/-- Select one original chart at each point. The orbit test continues to
hold for every pair of selected charts, even away from their centres. -/
theorem germs_of_open_cover (A : ι → Set J.obj.ratPt) (q : ∀ i, A i → Flag M)
    (ho : ∀ i, IsOpen (A i)) (cover : ∀ x, ∃ i, x ∈ A i)
    (hol : ∀ i y, HolAt (q i) y) (disc : ∀ i p, IsDiscrete (q i ⁻¹' {p}))
    (hor : ∀ i, BranchTransverse (Y := J.obj) (A i) (q i)) (orb : J.ArrowOrbits G A q) :
    ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
      J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  choose k hk using cover
  let L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x :=
    fun x ↦ ⟨A (k x), ho _, hk x, q (k x), hol _, disc _⟩
  refine ⟨L, ?_, fun x ↦ ((L x).branchHorizontal_iff).mpr (hor (k x))⟩
  intro x y r hx hy
  exact MulAction.mem_orbit_iff.mp (MulAction.orbit_eq_iff.mp (orb (k x) (k y) r hx hy).symm)

universe u

/-- Analytic input of Definition 1.2 for a fixed complex atlas, flag domain
and action. The index type is arbitrary. Fibres are tested locally at each
point of each representative, with no uniform choice of neighbourhood. -/
structure GermPresentation (G : Type) [Group G] (M : Model V) [MulAction G (Flag M)] where
  Index : Type u
  dom : Index → Set J.obj.ratPt
  val : ∀ i, dom i → Flag M
  isOpen : ∀ i, IsOpen (dom i)
  cover : ∀ x, ∃ i, x ∈ dom i
  hol : ∀ i y, HolAt (val i) y
  isolated : ∀ i x, ∀ᶠ y in 𝓝 x, val i y = val i x → y = x
  horizontal : ∀ i, BranchTransverse (Y := J.obj) (dom i) (val i)
  orbits : J.ArrowOrbits G dom val

/-- The local fibre condition suffices for the exact inputs of `of_branch_lifts`. -/
theorem germs_of_presentation (P : J.GermPresentation G M) :
    ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
      J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal :=
  J.germs_of_open_cover P.dom P.val P.isOpen P.cover P.hol
    (fun i ↦ (discrete_fibres_iff_isolated _).mpr (P.isolated i)) P.horizontal P.orbits

/-- Conversely the germs themselves give an open cover indexed by atlas points.
Thus existence is unchanged even if we require a small index type. -/
theorem nonempty_germPresentation_iff :
    Nonempty (GermPresentation.{0} J G M) ↔
      ∃ L : ∀ x : J.obj.ratPt, LiftGerm (Flag M) x,
        J.GermOrbits G L ∧ ∀ x, (L x).BranchHorizontal := by
  constructor
  · rintro ⟨P⟩
    exact J.germs_of_presentation P
  · rintro ⟨L, orb, hh⟩
    refine ⟨⟨J.obj.ratPt, fun x ↦ (L x).dom, fun x ↦ (L x).val, fun x ↦ (L x).isOpen,
      fun x ↦ ⟨x, (L x).mem⟩, fun x ↦ (L x).hol,
      fun x ↦ (discrete_fibres_iff_isolated _).mp (L x).discrete,
      fun x ↦ (L x).branchHorizontal_iff.mp (hh x), ?_⟩⟩
    intro x y r hx hy
    exact (MulAction.orbit_eq_iff.mpr (MulAction.mem_orbit_iff.mpr (orb x y r hx hy))).symm

end ComplexAtlas
end Positive.PathGeneration

#print axioms Positive.PathGeneration.horizontal_iff_griffiths
#print axioms Positive.PathGeneration.LiftGerm.branchHorizontal_iff
#print axioms Positive.PathGeneration.discrete_fibres_iff_isolated
#print axioms Positive.PathGeneration.ComplexAtlas.ArrowOrbits.overlap
#print axioms Positive.PathGeneration.ComplexAtlas.arrowOrbits_iff_quotient
#print axioms Positive.PathGeneration.ComplexAtlas.germs_of_open_cover
#print axioms Positive.PathGeneration.ComplexAtlas.germs_of_presentation
#print axioms Positive.PathGeneration.ComplexAtlas.nonempty_germPresentation_iff
end
