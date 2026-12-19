import DeepRegularCover

/-! # Ramification on one component of the regular cover in §4.3

The square with the actual model supplies a closed lift. Only one local
normal torus at a time is needed, and only infinite-order positive words
of total weight below the threshold have to survive reduction.
-/
open AlgebraicGeometry CategoryTheory Limits Filter Topology Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
noncomputable section
set_option maxHeartbeats 8500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace RegularLift
variable {G : Type} [Group G] {Q : FiniteImage G} {O Y Z A T : SchFT ℂ}
    {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G} {π : T ⟶ O}
    {ρ : A ⟶ O} {w : A ⟶ Z} {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y}
    {ι : Type} {I : ι → Y.X.IdealSheafData} {m t : ℕ}
    {b : Arc μ (Set.range j.hom)ᶜ}
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)

/-- One chart and one path suffice. No condition on zero weights, long
words or words of finite order is required here. -/
def ShortAt (I : ι → Y.X.IdealSheafData) (σ : FundamentalGroup O.ratPt o →* G)
    (m : ℕ) (Q : FiniteImage G) (b : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ (n : ℕ) (F : Slice j I b n) (v : ℂ × (Fin n → ℂ)) (hv : v ∈ domain n F.R)
    (p : Path o (normalTorus F.cont hv 1)),
    ∀ k : Fin n → ℕ, (∀ i, 0 < k i) → (∑ i, k i) < m →
      let g := word (fun i => σ (basedAxes (normalTorus F.cont hv) p i)) k
      Q.map g = 1 → IsOfFinOrder g

variable [ConnectedSpace O.X]

/-- The quotient chosen before the compactification upstairs supplies the
local test for every arc of every component. -/
theorem shortAt_of_avoids (sep : AvoidsLightWords (matrices hs he σ) m Q)
    (b : Arc μ (Set.range j.hom)ᶜ) : ShortAt I σ m Q b := by
  let : Finite ι := hs.finite
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active b.center I)
  let F := normalSlice hs he b e.symm
  let v := PathGeneration.LocalSystem.inner n F.pos
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let d := normalTorus F.cont v.property
  let p := PathConnectedSpace.somePath o (d 1)
  let c : SliceTuples j I o (normalSlice hs he) :=
    ⟨⟨n,basedAxes d p⟩,Z,μ,b,e.symm,v,v.property,p,rfl⟩
  refine ⟨n,F,v,v.property,p,?_⟩
  intro k _ hk g hq
  have h : g = 1 := sep c k hk hq
  rw [h]
  exact IsOfFinOrder.one

/-- The quotient representation kills the entire projected punctured disc.
The open of the model may be just one component of the realization. -/
theorem reduced_trivial (real : Realizes σ Q π) (e : A ⟶ T) (heq : e ≫ π = ρ)
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom) (b : Arc μ (Set.range j.hom)ᶜ) :
    ArcTrivial j (Q.map.comp σ) b := by
  subst ρ
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := real
  have : IsOpenImmersion w.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb
    inferInstance
  have hc : w ≫ μ = (e ≫ π) ≫ j := SFT.Hom.ext pb.w.symm
  obtain ⟨R,L,hR,hl,hL⟩ := b.punctured_lift w (complement_of_square pb)
  obtain ⟨s,hs₀,hsR⟩ := exists_between hR
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let r := PathConnectedSpace.somePath o ((e ≫ π).pt (L s))
  refine ⟨R,(e ≫ π).pt ∘ L,s,((e ≫ π).continuous_pt _).comp_continuousOn hl,hs₀,hsR,r,?_,?_⟩
  · intro z hz
    change (((e ≫ π) ≫ j).pt (L z)).val = _
    rw [← hc]
    exact congrArg μ.hom.pt (hL z hz)
  · rw [Disc.monodromy_eq_one_iff]
    exact quotient_of_closed_path B (z := e.pt (L s)) r
      ((transverseCircle hl hs₀ hsR).map (e.continuous_pt _))

include hs he in
/-- The contact estimate is for the total weight. The proof works on a
single slice, also at a crossing of several downstairs branches. -/
theorem trivial_of_short (free : TorsionFreeKernel Q) (short : ShortAt I σ m Q b)
    (reduced : ArcTrivial j (Q.map.comp σ) b)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) : ArcTrivial j σ b := by
  obtain ⟨n,F,v,hv,p,short⟩ := short
  let : Finite ι := hs.finite
  let : Fintype ι := Fintype.ofFinite ι
  have bound := (b.order_of_branches hs he F.branches F.analytic).trans ho.le
  obtain ⟨hfin,hle⟩ := orders_of_product F.analytic bound
  let k := fun i => analyticOrderNatAt (F.φ i) 0
  have hpos (i) : 0 < k i := by
    apply Nat.pos_of_ne_zero
    intro h
    exact ((F.analytic i).analyticOrderAt_ne_zero.mpr (F.zero i)) (by
      rw [← Nat.cast_analyticOrderNatAt (hfin i),show analyticOrderNatAt (F.φ i) 0 = 0 from h,
        Nat.cast_zero])
  let a := fun i => σ (basedAxes (normalTorus F.cont hv) p i)
  have hq : Q.map (word a k) = 1 := by
    rw [map_word]
    exact (clean_iff_slice_word hs he F hv p).mp (reduced.clean hs he)
  apply (clean_iff_arcTrivial hs he).mp
  apply (clean_iff_slice_word hs he F hv p).mpr
  exact free _ hq (short k hpos (hle.trans_lt ht) hq)

include hs he in
theorem trivial_of_low (real : Realizes σ Q π) (free : TorsionFreeKernel Q)
    (e : A ⟶ T) (heq : e ≫ π = ρ) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (short : ShortAt I σ m Q b) (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) :
    ArcTrivial j σ b :=
  trivial_of_short hs he free short (reduced_trivial real e heq pb b) ho ht

/-- An original system can be tested through a representation with torsion
kernel. In particular a finite kernel suffices. This is an equivalence on
the chosen model, without a torsion hypothesis on the original group. -/
theorem trivial_iff_original_finite {H : Type} [Group H]
    (τ : FundamentalGroup O.ratPt o →* H) (κ : H →* G)
    (hk : ∀ g, κ g = 1 → IsOfFinOrder g) (hσ : κ.comp τ = σ)
    (real : Realizes σ Q π) (free : TorsionFreeKernel Q)
    (e : A ⟶ T) (heq : e ≫ π = ρ) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (b : Arc μ (Set.range j.hom)ᶜ) : ArcTrivial j σ b ↔ ArcFinite j τ b := by
  subst σ
  constructor
  · rintro ⟨R,l,s,hl,hs₀,hsR,r,hp,h⟩
    refine ⟨R,l,s,hl,hs₀,hsR,r,hp,?_⟩
    rw [Disc.finite_iff_circle]
    exact hk _ ((Disc.monodromy_eq_one_iff _ hl hs₀ hsR r).mp h)
  · rintro ⟨R,l,s,hl,hs₀,hsR,r,hp,h⟩
    apply (arcTrivial_iff_arcFinite (torsionFreeOn_of_realizes real free e heq) pb b).mpr
    refine ⟨R,l,s,hl,hs₀,hsR,r,hp,?_⟩
    rw [Disc.finite_iff_circle] at h ⊢
    exact κ.isOfFinOrder h

omit [ConnectedSpace O.X] in
theorem torsion_of_finite_kernel {H : Type} [Group H] (κ : H →* G) [Finite κ.ker]
    (g : H) (hg : κ g = 1) : IsOfFinOrder g :=
  κ.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨g,hg⟩ : κ.ker))

include hs he in
/-- Restriction on the actual component first, then on the punctured disc.
The whole homomorphism vanishes for every choice of lift and base paths. -/
theorem restriction_of_low (real : Realizes σ Q π) (free : TorsionFreeKernel Q)
    (e : A ⟶ T) (heq : e ≫ π = ρ) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    (short : ShortAt I σ m Q b) (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m)
    {R s : ℝ} {L : ℂ → A.ratPt} (hl : ContinuousOn L (punctured R))
    (hL : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) (hs₀ : 0 < s) (hsR : s < R)
    {a : A.ratPt} (q : Path o (ρ.pt a)) (p : Path a (L s)) :
    Disc.monodromy (restrictRep σ ⟨ρ.pt,ρ.continuous_pt _⟩ (a := a) q) hl hs₀ hsR p = 1 := by
  rw [Disc.monodromy_restrict]
  refine (arcTrivial_iff_disc _ ?_ hs₀ hsR _).mp
    (trivial_of_low hs he real free e heq pb short ho ht)
  have hc : w ≫ μ = ρ ≫ j := SFT.Hom.ext pb.w.symm
  intro z hz
  change ((ρ ≫ j).pt (L z)).val = _
  rw [← hc]
  exact congrArg μ.hom.pt (hL z hz)

#print axioms shortAt_of_avoids
#print axioms reduced_trivial
#print axioms trivial_of_low
#print axioms trivial_iff_original_finite
#print axioms restriction_of_low
end RegularLift

open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Q478.Hodge Q478.Twelve.PeriodFrames Resolved RegularLift
attribute [local instance] discreteGL discreteGL_spec
attribute [local instance] FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT
namespace SelectedFrame.Restriction
attribute [local instance] SelectedFrame.Restriction.top
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} (r : F.Restriction)
    {Y Z A T : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {μ : Z ⟶ Y} {π : T ⟶ P.O} {ρ : A ⟶ P.O} {w : A ⟶ Z}
    {ι : Type} {I : ι → Y.X.IdealSheafData} {m t : ℕ}
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {q : FiniteImage (F.C.loopGroup r.b)}
    (real : Realizes r.monodromy q π) (free : TorsionFreeKernel q)
    (e : A ⟶ T) (heq : e ≫ π = ρ) (pb : IsPullback ρ.hom w.hom j.hom μ.hom)
    {b : Arc μ (Set.range j.hom)ᶜ}

/-- A test of the chosen frame system can use arbitrary closed paths in
the actual punctured disc, including all negative and multiple turns. -/
theorem fixed_all_iff_trivial {R s : ℝ} {l : ℂ → P.O.ratPt}
    (hl : ContinuousOn l (punctured R)) (hs₀ : 0 < s) (hsR : s < R)
    (p : Path r.o (l s)) :
    (∀ γ : FundamentalGroup (punctured R) (Disc.point hs₀ hsR),
      F.B.FixedLoop F.C.covering F.C.laws ((FundamentalGroup.map
        ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩ (Disc.point hs₀ hsR)) γ).toPath) ↔
      Disc.monodromy r.monodromy hl hs₀ hsR p = 1 := by
  let d : C(↥(punctured R),P.O.ratPt) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩
  have iffγ (γ : FundamentalGroup (punctured R) (Disc.point hs₀ hsR)) :
      F.B.FixedLoop F.C.covering F.C.laws ((FundamentalGroup.map d _ ) γ).toPath ↔
        Disc.monodromy r.monodromy hl hs₀ hsR p γ = 1 := by
    let δ := FundamentalGroup.map d (Disc.point hs₀ hsR) γ
    exact (F.B.fixedLoop_iff F.C.covering F.C.laws r.hv r.comparison δ.toPath).trans
      ((Window.monodromy_change r.hv p δ).symm.trans
        (r.comparison.restriction_eq_one F.C.deck F.C.equivariant F.C.covering F.C.laws
          r.hv r.chains r.x _).symm)
  constructor
  · exact fun h => MonoidHom.ext fun γ => (iffγ γ).mp (h γ)
  · intro h γ
    apply (iffγ γ).mpr
    rw [h]
    rfl

include real free heq pb in
/-- On the chosen component the atlas acts trivially exactly on arcs with
finite original image, also for an original group with a torsion kernel. -/
theorem atlasArc_iff_original_finite {B : Type} [Group B]
    (τ : FundamentalGroup P.O.ratPt r.o →* B) (κ : B →* F.C.loopGroup r.b)
    (hk : ∀ g, κ g = 1 → IsOfFinOrder g) (hσ : κ.comp τ = r.monodromy)
    (b : Arc μ (Set.range j.hom)ᶜ) :
    AtlasArc F.B F.C.covering F.C.laws j b ↔ ArcFinite j τ b := by
  exact (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o b).trans
    ((trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
      r.comparison r.chains r.x b).symm.trans
      (trivial_iff_original_finite τ κ hk hσ real free e heq pb b))

include hs he real free heq pb in
/-- Actual frame transport of a low arc. The hypotheses of `deep` supply
both the short-word condition and the free kernel. -/
theorem atlasArc_of_low (inertia : PreservesInertia (matrices hs he r.monodromy) m q)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m) :
    AtlasArc F.B F.C.covering F.C.laws j b := by
  have short := shortAt_of_avoids hs he (avoidsLightPowers_of_inertia inertia).light b
  apply (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o b).mpr
  apply (trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
    r.comparison r.chains r.x b).mp
  exact trivial_of_low hs he real free e heq pb short ho ht

include real free heq pb in
/-- Test the original action on the very same projected disc and with
any base path. No chart, short-word bound or contact estimate is needed
for this equivalence. -/
theorem fixed_all_iff_original_finite {B : Type} [Group B]
    (τ : FundamentalGroup P.O.ratPt r.o →* B) (κ : B →* F.C.loopGroup r.b)
    (hk : ∀ g, κ g = 1 → IsOfFinOrder g) (hσ : κ.comp τ = r.monodromy)
    {R s : ℝ} {l : ℂ → P.O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) (p : Path r.o (l s)) :
    (∀ γ : FundamentalGroup (punctured R) (Disc.point hs₀ hsR),
      F.B.FixedLoop F.C.covering F.C.laws ((FundamentalGroup.map
        ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩ (Disc.point hs₀ hsR)) γ).toPath) ↔
      Finite (Disc.monodromy τ hl hs₀ hsR p).range := by
  rw [r.fixed_all_iff_trivial hl hs₀ hsR p, ← arcTrivial_iff_disc hl hp hs₀ hsR p,
    ← arcFinite_iff_disc hl hp hs₀ hsR p]
  exact trivial_iff_original_finite τ κ hk hσ real free e heq pb b

include hs he real free heq pb in
/-- No choice of a trivializing frame is required. Every subdivision of
every loop fixes every frame on the low-contact disc. -/
theorem fixed_all_of_low (short : ShortAt I r.monodromy m q b)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m)
    {R s : ℝ} {l : ℂ → P.O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) :
    ∀ γ : FundamentalGroup (punctured R) (Disc.point hs₀ hsR),
      F.B.FixedLoop F.C.covering F.C.laws ((FundamentalGroup.map
        ⟨_,continuousOn_iff_continuous_domRestrict.mp hl⟩ (Disc.point hs₀ hsR)) γ).toPath := by
  have := ret_ratPt_connected P.O
  have := ret_ratPt_locallyPathConnected P.O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := P.O.ratPt)
  let p := PathConnectedSpace.somePath r.o (l s)
  exact (r.fixed_all_iff_trivial hl hs₀ hsR p).mpr ((arcTrivial_iff_disc hl hp hs₀ hsR p).mp
    (trivial_of_low hs he real free e heq pb short ho ht))

include hs he real free heq pb in
/-- Full positive box separation is used here only through its restriction
to the single torus of the arc. The conclusion concerns the unreduced
representation on the chosen disc, with no base-path choices suppressed. -/
theorem original_finite_of_low (inertia : PreservesInertia (matrices hs he r.monodromy) m q)
    {B : Type} [Group B] (τ : FundamentalGroup P.O.ratPt r.o →* B)
    (κ : B →* F.C.loopGroup r.b) (hk : ∀ g, κ g = 1 → IsOfFinOrder g)
    (hσ : κ.comp τ = r.monodromy)
    (ho : analyticOrderAt b.trace 0 = (t : ℕ∞)) (ht : t < m)
    {R s : ℝ} {l : ℂ → P.O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (b.p z))
    (hs₀ : 0 < s) (hsR : s < R) (p : Path r.o (l s)) :
    Finite (Disc.monodromy τ hl hs₀ hsR p).range := by
  have short := shortAt_of_avoids hs he (avoidsLightPowers_of_inertia inertia).light b
  exact (r.fixed_all_iff_original_finite real free e heq pb τ κ hk hσ hl hp hs₀ hsR p).mp
    (r.fixed_all_of_low hs he real free e heq pb short ho ht hl hp hs₀ hsR)

include hs he real free heq pb in
/-- Keep the supplied splitting, including its numbering of the boundary
components. Only arcs on the smooth stratum of each selected component
need to satisfy the short-word test. -/
theorem selected_ideal_of_short
    (D : Split μ (Set.range j.hom)ᶜ (AtlasArc F.B F.C.covering F.C.laws j))
    (short : ∀ i ∈ D.selected, ∀ c : Arc μ (Set.range j.hom)ᶜ,
      Single D.J i c → ShortAt I r.monodromy m q c) :
    (boundaryIdeal (Set.range j.hom)ᶜ).comap μ.hom ≤ boundaryIdeal D.divisor ^ m := by
  classical
  have h := SNC.nc (show SNC Y.π (Set.range j.hom)ᶜ from ⟨ι,I,hs,he⟩)
  have hu : (((boundaryIdeal (Set.range j.hom)ᶜ).comap μ.hom).support : Set Z.X) =
      ⋃ i, ((D.J i).support : Set Z.X) := by
    ext x
    rw [Set.mem_iUnion]
    exact (mem_support_comap _ _ _).trans
      ((mem_support_boundaryIdeal h.isClosed).trans (D.support x))
  obtain ⟨a,_,ha⟩ := D.hs.exists_decomposition D.irred _
    (fun x => ⟨_,((cuts_boundary h.isCartier).comap μ.hom).stalk x⟩) hu
  apply ideal_le μ.hom D.hs ha (Function.Embedding.subtype D.selected)
  intro i
  obtain ⟨c,hc,hn⟩ := (D.active i.val).mp i.property
  apply le_of_not_gt
  intro hlt
  apply hn
  apply (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o c).mpr
  apply (trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
    r.comparison r.chains r.x c).mp
  exact trivial_of_low hs he real free e heq pb (short _ i.property c hc)
    (single_order D.hs D.support ha hc) hlt

include hs he real free heq pb in
/-- The ideal inequality for any already selected divisor on this model.
A global choice of quotient discharges all local tests simultaneously. -/
theorem selected_ideal (inertia : PreservesInertia (matrices hs he r.monodromy) m q)
    (D : Split μ (Set.range j.hom)ᶜ (AtlasArc F.B F.C.covering F.C.laws j)) :
    (boundaryIdeal (Set.range j.hom)ᶜ).comap μ.hom ≤ boundaryIdeal D.divisor ^ m :=
  r.selected_ideal_of_short hs he real free e heq pb D
    (fun _ _ c _ => shortAt_of_avoids hs he (avoidsLightPowers_of_inertia inertia).light c)

#print axioms fixed_all_iff_trivial
#print axioms atlasArc_iff_original_finite
#print axioms atlasArc_of_low
#print axioms fixed_all_iff_original_finite
#print axioms fixed_all_of_low
#print axioms original_finite_of_low
#print axioms selected_ideal
end SelectedFrame.Restriction
end
end Positive.Active
