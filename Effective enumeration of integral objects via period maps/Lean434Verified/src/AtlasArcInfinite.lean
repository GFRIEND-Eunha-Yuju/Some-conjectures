import ArcSelberg
import AtlasArc
import ArcRestriction

/-! # Infinite monodromy of actual arcs on a Selberg refinement

The original representation is tested upstairs on a model of a component of
the finite cover. The torsion-free kernel removes the distinction between
finite and trivial monodromy. -/
open AlgebraicGeometry CategoryTheory Filter Topology Metric Set Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData
open Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison PathGeneration PathGeneration.LocalSystem TransportAdapter
noncomputable section
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false

variable {G : Type} [Group G] {Q : FiniteImage G} {R s : ℝ}

section Realization
variable {P X : Type} [TopologicalSpace P] [TopologicalSpace X] {p : P → X}
    {o : X} {σ : FundamentalGroup X o →* G} {hp : IsCoveringMap p}

/-- A closed lift forces the finite translation to be the identity, for any
change of base path and even when the realization is disconnected. -/
theorem quotient_of_closed_path (B : BasedFrame hp σ Q) {z : P} (r : Path o (p z))
    (u : Path z z) :
    Q.map (σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
      (FundamentalGroup.fromPath (.mk (u.map hp.continuous))))) = 1 := by
  let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (u.map hp.continuous))
  let y : p ⁻¹' {p z} := ⟨z,rfl⟩
  have hy : hp.monodromyPerm (p z) γ y = y := by
    change hp.monodromy γ.toPath y = y
    apply hp.monodromy_eq_of_map_eq (.mk u)
    rfl
  obtain ⟨a,ha⟩ := (B.along r).surjective y
  rw [← ha, B.along_follow] at hy
  exact mul_eq_right.mp ((B.along r).injective hy)

end Realization

section Disc
variable {X : Type} [TopologicalSpace X] {o : X}

/-- Finiteness of the full image is equivalent to finite order of the actual
circle, without any assumption on the target group or on a realization. -/
theorem Disc.finite_iff_circle (τ : FundamentalGroup X o →* G) {l : ℂ → X}
    (hl : ContinuousOn l (punctured R)) (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    Finite (Disc.monodromy τ hl hs hsR r).range ↔
      IsOfFinOrder (τ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
        (FundamentalGroup.fromPath (.mk (transverseCircle hl hs hsR))))) := by
  classical
  let φ := Disc.monodromy τ hl hs hsR r
  let γ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Disc.generator hs hsR))
  change Finite φ.range ↔ IsOfFinOrder (φ γ)
  constructor
  · intro h
    exact φ.range.subtype.isOfFinOrder (isOfFinOrder_of_finite (φ.rangeRestrict γ))
  · intro h
    have sub : (φ.range : Set G) ⊆
        ((Finset.range (orderOf (φ γ))).image (φ γ ^ ·) : Set G) := by
      rintro _ ⟨δ,rfl⟩
      obtain ⟨k,rfl⟩ := Disc.exists_zpow hs hsR δ
      apply h.mem_zpowers_iff_mem_range_orderOf.mp
      exact Subgroup.mem_zpowers_iff.mpr ⟨k,(map_zpow φ γ k).symm⟩
    exact ((Finset.finite_toSet _).subset sub).to_subtype

end Disc

variable {O Y Z A T : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom] {μ : Z ⟶ Y}
    {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G} {c : Arc μ (Set.range j.hom)ᶜ}
    {π : T ⟶ O} {ρ : A ⟶ O} {w : A ⟶ Z}

/-- Torsion cannot survive on a closed loop of the model open. No surjectivity
of the representation, transitivity of the sheets or normality of A is used. -/
def TorsionFreeOn (σ : FundamentalGroup O.ratPt o →* G) (ρ : A ⟶ O) : Prop :=
  ∀ (z : A.ratPt) (r : Path o (ρ.pt z)) (u : Path z z),
    let g := σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm
      (FundamentalGroup.fromPath (.mk (u.map (ρ.continuous_pt _)))))
    IsOfFinOrder g → g = 1

theorem torsionFreeOn_of_realizes (real : Realizes σ Q π) (free : TorsionFreeKernel Q)
    (e : A ⟶ T) (he : e ≫ π = ρ) : TorsionFreeOn σ ρ := by
  subst ρ
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := real
  intro z r u g
  exact free g (quotient_of_closed_path B (z := e.pt z) r (u.map (e.continuous_pt _)))

/-- A transverse circle of *any* actual lift detects finiteness of the
original monodromy on the punctured disc. -/
theorem arcTrivial_iff_finite_lift (free : TorsionFreeOn σ ρ) (hc : w ≫ μ = ρ ≫ j)
    {L : ℂ → A.ratPt} (hl : ContinuousOn L (punctured R))
    (hp : ∀ z ∈ punctured R, (w.pt (L z)).val = c.p z)
    (hs : 0 < s) (hsR : s < R) (r : Path o (ρ.pt (L s))) :
    ArcTrivial j σ c ↔ Finite (Disc.monodromy σ
      ((ρ.continuous_pt _).comp_continuousOn hl) hs hsR r).range := by
  have hg : ∀ z ∈ punctured R, (j.pt (ρ.pt (L z))).val = μ.hom.pt (c.p z) := by
    intro z hz
    change ((ρ ≫ j).pt (L z)).val = _
    rw [← hc]
    exact congrArg μ.hom.pt (hp z hz)
  rw [arcTrivial_iff_disc ((ρ.continuous_pt _).comp_continuousOn hl) hg hs hsR r,
    Disc.monodromy_eq_one_iff, Disc.finite_iff_circle]
  exact ⟨fun h => h.symm ▸ IsOfFinOrder.one, free (L s) r (transverseCircle hl hs hsR)⟩

/-- Intrinsic finite monodromy, with no model chart or radius fixed. -/
def ArcFinite (j : O ⟶ Y) (σ : FundamentalGroup O.ratPt o →* G)
    (c : Arc μ (Set.range j.hom)ᶜ) : Prop :=
  ∃ (R : ℝ) (l : ℂ → O.ratPt) (s : ℝ) (hl : ContinuousOn l (punctured R))
    (hs : 0 < s) (hsR : s < R) (r : Path o (l s)),
    (∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (c.p z)) ∧
    Finite (Disc.monodromy σ hl hs hsR r).range

/-- Finiteness for one projected disc implies finiteness for every choice of
disc, radius and connecting path, by conjugacy of the actual circles. -/
theorem arcFinite_iff_disc {l : ℂ → O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (c.p z))
    (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    ArcFinite j σ c ↔ Finite (Disc.monodromy σ hl hs hsR r).range := by
  refine ⟨?_,fun h => ⟨R,l,s,hl,hs,hsR,r,hp,h⟩⟩
  rintro ⟨R',l',s',hl',hs',hsR',r',hp',h⟩
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (hs'.trans hsR') (hs.trans hsR))
  obtain ⟨htR',htR⟩ := lt_min_iff.mp ht'
  have he := LoopTransport.of_pointwise (p := transverseCircle hl' ht htR')
      (q := transverseCircle hl ht htR) (fun u => (j.isOpenEmbedding_pt _).injective
        (Subtype.ext ((hp' _ (circle_mem ht htR' u)).trans (hp _ (circle_mem ht htR u)).symm)))
  have hc := ((LoopTransport.circles hl' hs' hsR' ht htR').trans he).trans
    (LoopTransport.circles hl ht htR hs hsR)
  rw [Disc.finite_iff_circle] at h ⊢
  exact (σ.map_isConj (hc.isConj r' r)).isOfFinOrder h

/-- The cartesian square produces the lift. On the chosen refinement every
finite arc has trivial original monodromy. -/
theorem arcTrivial_iff_arcFinite [ConnectedSpace O.X] (free : TorsionFreeOn σ ρ)
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom) (c : Arc μ (Set.range j.hom)ᶜ) :
    ArcTrivial j σ c ↔ ArcFinite j σ c := by
  have : IsOpenImmersion w.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb
    inferInstance
  have hc : w ≫ μ = ρ ≫ j := SFT.Hom.ext pb.w.symm
  obtain ⟨R,L,hR,hl,hp⟩ := c.punctured_lift w (complement_of_square pb)
  obtain ⟨s,hs,hsR⟩ := exists_between hR
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let r := PathConnectedSpace.somePath o (ρ.pt (L s))
  rw [arcTrivial_iff_finite_lift free hc hl hp hs hsR r]
  symm
  apply arcFinite_iff_disc
  intro z hz
  change ((ρ ≫ j).pt (L z)).val = _
  rw [← hc]
  exact congrArg μ.hom.pt (hp z hz)

section Atlas
variable {S : Scheme.{0}} {D : Atlas S} {J : ComplexAtlas D}
    {X E V : Type} [TopologicalSpace X] [TopologicalSpace E] [TopologicalSpace V]
    {f : E → J.obj.ratPt} {L : J.arr.ratPt → E → E} {act : G → E → E} {b : E}
    {v : V → O.ratPt} {B : Window J.source J.target X O.ratPt} [ConnectedSpace O.X]
    (F : Deck f act) (eq : Equivariant f act J.source L) (hf : IsCoveringMap f)
    (h : J.Laws f L) (hv : IsCoveringMap v) (Δ : B.Comparison f L v)
    (C : Chains f J.source L b) (x : B.base ⁻¹' {o})
    (free : TorsionFreeOn (Δ.restriction F eq hf h hv C x) ρ)
    (pb : IsPullback ρ.hom w.hom j.hom μ.hom)

include free pb in
theorem atlasArc_iff_arcFinite (c : Arc μ (Set.range j.hom)ᶜ) :
    AtlasArc B hf h j c ↔ ArcFinite j (Δ.restriction F eq hf h hv C x) c :=
  (atlasArc_iff B hf h hv Δ o c).trans ((trivial_iff_fixed F eq hf h hv Δ C x c).symm.trans
    (arcTrivial_iff_arcFinite free pb c))

include free pb in
/-- Infinite image of the entire punctured disc, on any chosen projection.
`Disc.finite_iff_circle` also gives infinite order of its meridian. -/
theorem not_atlasArc_iff_infinite {l : ℂ → O.ratPt} (hl : ContinuousOn l (punctured R))
    (hp : ∀ z ∈ punctured R, (j.pt (l z)).val = μ.hom.pt (c.p z))
    (hs : 0 < s) (hsR : s < R) (r : Path o (l s)) :
    ¬ AtlasArc B hf h j c ↔ Infinite (Disc.monodromy (Δ.restriction F eq hf h hv C x)
      hl hs hsR r).range := by
  rw [atlasArc_iff_arcFinite F eq hf h hv Δ C x free pb c, arcFinite_iff_disc hl hp hs hsR r,
    not_finite_iff_infinite]

include free pb in
/-- The selected logarithmic components are exactly those witnessed by an
actual lifted transverse disc with infinite original monodromy. -/
theorem Split.mem_selected_iff_infinite
    (P : Split μ (Set.range j.hom)ᶜ (AtlasArc B hf h j)) (i : Fin P.n) :
    i ∈ P.selected ↔ ∃ (c : Arc μ (Set.range j.hom)ᶜ) (R : ℝ) (u : ℂ → A.ratPt)
      (s : ℝ) (hu : ContinuousOn u (punctured R)) (hs : 0 < s) (hsR : s < R)
      (r : Path o (ρ.pt (u s))), Single P.J i c ∧
      (∀ z ∈ punctured R, (w.pt (u z)).val = c.p z) ∧
      Infinite (Disc.monodromy (Δ.restriction F eq hf h hv C x)
        ((ρ.continuous_pt _).comp_continuousOn hu) hs hsR r).range := by
  have : IsOpenImmersion w.hom := MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb
    inferInstance
  have hc : w ≫ μ = ρ ≫ j := SFT.Hom.ext pb.w.symm
  have iff_lift (c : Arc μ (Set.range j.hom)ᶜ) {R s : ℝ} {u : ℂ → A.ratPt}
      (hu : ContinuousOn u (punctured R)) (hp : ∀ z ∈ punctured R, (w.pt (u z)).val = c.p z)
      (hs : 0 < s) (hsR : s < R) (r : Path o (ρ.pt (u s))) :
      ¬ AtlasArc B hf h j c ↔ Infinite (Disc.monodromy (Δ.restriction F eq hf h hv C x)
        ((ρ.continuous_pt _).comp_continuousOn hu) hs hsR r).range := by
    rw [atlasArc_iff B hf h hv Δ o c, ← trivial_iff_fixed F eq hf h hv Δ C x c,
      arcTrivial_iff_finite_lift free hc hu hp hs hsR r, not_finite_iff_infinite]
  rw [P.active]
  constructor
  · rintro ⟨c,hi,hn⟩
    obtain ⟨R,u,hR,hu,hp⟩ := c.punctured_lift w (complement_of_square pb)
    obtain ⟨s,hs,hsR⟩ := exists_between hR
    have := ret_ratPt_connected O
    have := ret_ratPt_locallyPathConnected O
    have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
    let r := PathConnectedSpace.somePath o (ρ.pt (u s))
    exact ⟨c,R,u,s,hu,hs,hsR,r,hi,hp,(iff_lift c hu hp hs hsR r).mp hn⟩
  · rintro ⟨c,R,u,s,hu,hs,hsR,r,hi,hp,hinf⟩
    exact ⟨c,hi,(iff_lift c hu hp hs hsR r).mpr hinf⟩

end Atlas

#print axioms Disc.finite_iff_circle
#print axioms torsionFreeOn_of_realizes
#print axioms arcTrivial_iff_finite_lift
#print axioms arcTrivial_iff_arcFinite
#print axioms not_atlasArc_iff_infinite
#print axioms Split.mem_selected_iff_infinite
end
end Positive.Active
