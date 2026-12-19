import PathStabilizer
import ActiveMeridian

/-!
# From a based local system to the marked meridians of §4.3

The path to a normal torus is traversed before its coordinate loop and
retraced afterwards. Transporting sheet coordinates in the same direction
identifies the endpoint of every lift. All meridians on that torus use the
same relabelling. A component inherits the labels by restriction.
-/

noncomputable section
open Q478.Cover Q478.Cover.BoundaryInertia Set Topology
open AlgebraicGeometry CategoryTheory Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry

namespace Positive.PathGeneration
open TransverseOrders TransportAdapter
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6000
set_option backward.isDefEq.respectTransparency false

namespace LocalSystem

variable {X P P' G : Type} [TopologicalSpace X] [TopologicalSpace P] [TopologicalSpace P']
    [Group G] {p : P → X} {p' : P' → X} {x y : X} {n : ℕ} {R : ℝ}
    {Q : FiniteImage G} {T : Fin n → G}

/-- A fixed point in the punctured chart, also for zero normal coordinates. -/
def inner (n : ℕ) (h : 0 < R) : domain n R := by
  have hh := half_pos h
  refine ⟨(0,fun _ => ↑(R / 2)),by simpa using h,fun i => ⟨Complex.ofReal_ne_zero.mpr hh.ne',?_⟩⟩
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] using half_lt_self h

/-- The normal torus associated to a point of the punctured chart. -/
def normalTorus {χ : ℂ × (Fin n → ℂ) → X} (hc : ContinuousOn χ (domain n R))
    {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n R) : C(Fin n → Circle, X) :=
  ⟨torus χ v, hc.comp_continuous (f := fun θ : Fin n → Circle =>
    (v.1,fun i => v.2 i * (θ i : ℂ))) (by fun_prop) (fun θ =>
      ⟨hv.1, fun i => ⟨mul_ne_zero (hv.2 i).1 (θ i).coe_ne_zero,
        by simpa using (hv.2 i).2⟩⟩)⟩

/-- Each generator is the image of the actual coordinate circle. -/
def axis (d : C(Fin n → Circle, X)) (i : Fin n) : FundamentalGroup X (d 1) :=
  FundamentalGroup.map d 1 (loopClass _ (axisLoop turn i))

/-- Close the generators using a single path to the base of the torus. -/
def basedAxes (d : C(Fin n → Circle, X)) (r : Path x (d 1)) (i : Fin n) :
    FundamentalGroup X x :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm (axis d i)

theorem basedAxes_commute (d : C(Fin n → Circle, X)) (r : Path x (d 1)) (i j : Fin n) :
    Commute (basedAxes d r i) (basedAxes d r j) :=
  (((Commute.all (axisLoop turn i) (axisLoop turn j)).map (loopClass _)).map
    (FundamentalGroup.map d 1)).map (FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm

/-- One identification at the base point. The image of the representation may
be a proper subgroup of the finite group, with several orbits. -/
structure BasedFrame (hp : IsCoveringMap p) (σ : FundamentalGroup X x →* G)
    (Q : FiniteImage G) where
  coord : Q.carrier ≃ (p ⁻¹' {x})
  follow : ∀ γ z, hp.monodromyPerm x γ (coord z) = coord (Q.map (σ γ) * z)

namespace BasedFrame
variable {hp : IsCoveringMap p} {σ : FundamentalGroup X x →* G}
    (B : BasedFrame hp σ Q)

/-- Parallel transport gives bijections, even if the cover is disconnected. -/
def along (r : Path x y) : Q.carrier ≃ (p ⁻¹' {y}) :=
  B.coord.trans {
    toFun := hp.monodromy (.mk r)
    invFun := hp.monodromy (Path.Homotopic.Quotient.mk r).symm
    left_inv := by
      intro z
      rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.trans_symm, hp.monodromy_refl]
      rfl
    right_inv := by
      intro z
      rw [← hp.monodromy_trans_apply, Path.Homotopic.Quotient.symm_trans, hp.monodromy_refl]
      rfl }

theorem along_follow (r : Path x y) (γ : FundamentalGroup X y) (z : Q.carrier) :
    hp.monodromyPerm y γ (B.along r z) = B.along r
      (Q.map (σ ((FundamentalGroup.fundamentalGroupMulEquivOfPath r).symm γ)) * z) := by
  apply (B.along r).symm.injective
  rw [Equiv.symm_apply_apply]
  apply B.coord.injective
  change B.coord (B.coord.symm (hp.monodromy (Path.Homotopic.Quotient.mk r).symm
    (hp.monodromy γ.toPath (hp.monodromy (.mk r) (B.coord z))))) = _
  rw [Equiv.apply_symm_apply, ← B.follow, ← hp.monodromy_trans_apply,
    ← hp.monodromy_trans_apply]
  rfl

/-- The two transports differ by a single translation independent of the sheet. -/
theorem along_change (r s : Path x y) (z : Q.carrier) :
    B.along r z = B.along s (Q.map (σ (FundamentalGroup.fromPath
      ((Path.Homotopic.Quotient.mk r).trans (Path.Homotopic.Quotient.mk s).symm))) * z) := by
  apply (B.along s).symm.injective
  rw [Equiv.symm_apply_apply]
  apply B.coord.injective
  change B.coord (B.coord.symm (hp.monodromy (Path.Homotopic.Quotient.mk s).symm
    (hp.monodromy (.mk r) (B.coord z)))) = _
  rw [Equiv.apply_symm_apply, ← B.follow, ← hp.monodromy_trans_apply]
  rfl

include B in
/-- Every lifted path, including a lift starting on any other orbit, obeys
one left translation rule. Only the unreduced meridians are compared. -/
theorem axisAction (d : C(Fin n → Circle, X)) (r : Path x (d 1)) (g : G)
    (he : ∀ i, σ (basedAxes d r i) = g * T i * g⁻¹) : AxisAction p T Q d := by
  refine ⟨g,(B.along r).symm,?_⟩
  intro i u v l hl
  have hv : hp.monodromyPerm (d 1) (axis d i) u = v := by
    change hp.monodromy (axis d i).toPath u = v
    apply hp.monodromy_eq_of_map_eq (.mk l)
    have eq : l.map hp.continuous =
        ((loopPath (axisLoop turn i)).map d.continuous).cast u.property v.property :=
      Path.ext (funext hl)
    exact congrArg Path.Homotopic.Quotient.mk eq
  rw [← hv, ← he]
  obtain ⟨z,rfl⟩ := (B.along r).surjective u
  rw [B.along_follow, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

end BasedFrame

omit [TopologicalSpace X] in
/-- Restrict the markings to a selected component, or to any further cover.
This only uses the commuting triangle on complex points. -/
theorem restrict_axis {d : (Fin n → Circle) → X} (h : AxisAction p T Q d)
    (j : C(P',P)) (hj : ∀ z, p (j z) = p' z) : AxisAction p' T Q d := by
  obtain ⟨g,F,hF⟩ := h
  let incl : (p' ⁻¹' {d 1}) → (p ⁻¹' {d 1}) := fun z => ⟨j z.val,(hj z.val).trans z.property⟩
  exact ⟨g,F ∘ incl,fun i u v l hl =>
    hF i (incl u) (incl v) (l.map j.continuous) fun t => (hj _).trans (hl t)⟩

section Slice
open OrderComparison Active
variable {O Y A : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {o : O.ratPt} {π : A ⟶ O} {Z : SchFT ℂ} {μ : Z ⟶ Y}

/-- A tuple of based loops realized on one of the actual SNC slices. The
existential quantifiers here do not involve any finite quotient or cover. -/
def Realized (o : O.ratPt) (n : ℕ) (δ : Fin n → FundamentalGroup O.ratPt o) : Prop :=
  ∃ (Z : SchFT ℂ) (μ : Z ⟶ Y) (b : Arc μ (Set.range j.hom)ᶜ)
    (e : Fin n ≃ Scheme.Hom.active b.center I),
    let F := slice hs he b e
    ∃ (v : ℂ × (Fin n → ℂ)) (hv : v ∈ domain n F.R)
      (r : Path o (normalTorus F.cont hv 1)), δ = basedAxes (normalTorus F.cont hv) r

/-- Small index type even though arcs range over all finite type schemes. -/
abbrev Tuples (o : O.ratPt) :=
  {d : Σ n : ℕ, Fin n → FundamentalGroup O.ratPt o // Realized hs he o d.1 d.2}

/-- The actual matrices before finite reduction. -/
def generators (σ : FundamentalGroup O.ratPt o →* G) (d : Tuples hs he o) (i : Fin d.val.1) :=
  σ (d.val.2 i)

omit [Fintype ι] in
theorem generators_commute (σ : FundamentalGroup O.ratPt o →* G)
    (d : Tuples hs he o) (i j : Fin d.val.1) :
    Commute (generators hs he σ d i) (generators hs he σ d j) := by
  obtain ⟨Z,μ,b,e,v,hv,r,hδ⟩ := d.property
  unfold generators
  rw [hδ]
  exact (basedAxes_commute _ _ _ _).map σ

omit [Fintype ι] in
/-- Every choice of ordering, point of the punctured polydisc and connecting
path works. One marking at `o` suffices, including for disconnected covers. -/
theorem marked_of_path {hp : IsCoveringMap (π.pt : A.ratPt → O.ratPt)}
    {σ : FundamentalGroup O.ratPt o →* G} (B : BasedFrame hp σ Q)
    (b : Arc μ (Set.range j.hom)ᶜ) (e : Fin n ≃ Scheme.Hom.active b.center I)
    {v : ℂ × (Fin n → ℂ)} (hv : v ∈ domain n (slice hs he b e).R)
    (r : Path o (normalTorus (slice hs he b e).cont hv 1)) :
    ∃ (d : Tuples hs he o) (e' : Fin d.val.1 ≃ Scheme.Hom.active b.center I),
      Marked hs he π (generators hs he σ) Q b d e' := by
  let f := normalTorus (slice hs he b e).cont hv
  let d : Tuples hs he o := ⟨⟨n,basedAxes f r⟩,Z,μ,b,e,v,hv,r,rfl⟩
  exact ⟨d,e,v,hv,B.axisAction f r 1 (fun i => by simp [generators,d])⟩

/-- Markings on all SNC slices without a finiteness assumption on the set
of arcs, choices of radii or changes of base path. -/
theorem markings [PathConnectedSpace O.ratPt] {hp : IsCoveringMap (π.pt : A.ratPt → O.ratPt)}
    {σ : FundamentalGroup O.ratPt o →* G} (B : BasedFrame hp σ Q) :
    Markings hs he π (generators hs he σ) Q := by
  intro Z μ b
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active b.center I)
  let F := slice hs he b e.symm
  exact marked_of_path hs he B b e.symm (inner n F.pos).property (PathConnectedSpace.somePath _ _)

omit [Fintype ι] in
/-- A map from a selected component into the finite model suffices. No fibre
surjectivity, monodromy identity or lifting hypothesis on the component. -/
theorem markings_restrict {A' : SchFT ℂ} {π' : A' ⟶ O} (j' : A' ⟶ A) (hj : j' ≫ π = π')
    {L : Type} {k : L → ℕ} {T : (c : L) → Fin (k c) → G}
    (h : Markings hs he π T Q) : Markings hs he π' T Q := by
  intro Z μ b
  obtain ⟨c,e,v,hv,hax⟩ := h μ b
  refine ⟨c,e,v,hv,restrict_axis hax ⟨j'.pt,j'.continuous_pt _⟩ ?_⟩
  subst π'
  intro z
  rfl

end Slice

section Reduction
variable {L : Type} {k : L → ℕ}

/-- The only finiteness input required of an unbounded collection of charts
is finiteness of the conjugacy classes of the bounded products. -/
def classes (T : (c : L) → Fin (k c) → G) (m : ℕ) : Set (ConjClasses G) :=
  Set.range fun z : Σ c : L, Fin (k c) → Fin m => ConjClasses.mk (boundaryWord (T z.1) z.2)

theorem classes_finite [Finite L] (T : (c : L) → Fin (k c) → G) (m : ℕ) :
    (classes T m).Finite := Set.finite_range _

/-- Finiteness can be checked in the fundamental group before choosing a
representation, or after passing to any of its images. -/
theorem classes_map {J : Type} [Group J] (σ : G →* J) {T : (c : L) → Fin (k c) → G}
    {m : ℕ} (h : (classes T m).Finite) : (classes (fun c i => σ (T c i)) m).Finite := by
  apply (h.image (ConjClasses.map σ)).subset
  rintro _ ⟨⟨c,t⟩,rfl⟩
  refine ⟨ConjClasses.mk (boundaryWord (T c) t),⟨⟨c,t⟩,rfl⟩,?_⟩
  exact congrArg ConjClasses.mk (map_word σ (T c) (fun i => (t i).val))

/-- Select one actual chart for each class of bounded products. A single
matrix reduction on this finite list works for all the original charts. -/
theorem reduce_classes {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    (H : Subgroup (M ≃ₗ[ℝ] M)) (hH : H.FG) (T : (c : L) → Fin (k c) → H) (m : ℕ)
    (h : (classes T m).Finite) (S : Set H) (hS : S.Finite) :
    ∃ q : FiniteImage H, BoundaryReduction T m S q := by
  let : Finite (classes T m) := h.to_subtype
  have repr (w : classes T m) : ∃ z : Σ c : L, Fin (k c) → Fin m,
      ConjClasses.mk (boundaryWord (T z.1) z.2) = w.val := w.property
  choose z hz using repr
  obtain ⟨q,red⟩ := reduce_image H hH (complexMatrix M) (complexMatrix_injective M)
    (fun w => T (z w).1) m S hS
  have inertia : PreservesInertia T m q := by
    intro c a ha
    let w : classes T m := ⟨ConjClasses.mk (word (T c) a),⟨c,fun i => ⟨a i,ha i⟩⟩,rfl⟩
    obtain ⟨g,hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hz w))
    let t := fun i => ((z w).2 i).val
    have eq : word (fun i => g * T (z w).1 i * g⁻¹) t = word (T c) a :=
      (map_word (MulAut.conj g).toMonoidHom (T (z w).1) t).symm.trans hg
    rw [← eq]
    exact (red.conjugate (fun _ => g)).inertia w t (fun i => ((z w).2 i).isLt)
  exact ⟨q,red.normal,red.index,inertia,inertia.separates,red.distinguish,red.stabilizer⟩

end Reduction
section Realization
open Active
variable {O Y A : SchFT ℂ} {j : O ⟶ Y} [IsOpenImmersion j.hom]
    {ι : Type} [Fintype ι] {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ y, y ∈ (Set.range j.hom)ᶜ ↔ ∃ i, y ∈ (I i).support)
    {o : O.ratPt} {M : Type} [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
    [TopologicalSpace (M ≃ₗ[ℝ] M)] [DiscreteTopology (M ≃ₗ[ℝ] M)]

/-- A finite étale model realizing the given representation at just one point. -/
def Realizes (σ : FundamentalGroup O.ratPt o →* G) (Q : FiniteImage G) (π : A ⟶ O) : Prop :=
  IsFinite π.hom ∧ Etale π.hom ∧ Surjective π.hom ∧
    ∃ hp : IsCoveringMap (π.pt : A.ratPt → O.ratPt), Nonempty (BasedFrame hp σ Q)

/-- The scheme's connectedness suffices for transport to all analytic points. -/
theorem Realizes.markings [ConnectedSpace O.X] {σ : FundamentalGroup O.ratPt o →* G}
    {π : A ⟶ O} (h : Realizes σ Q π) : Markings hs he π (generators hs he σ) Q := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  obtain ⟨_,_,_,hp,⟨B⟩⟩ := h
  intro Z μ b
  exact LocalSystem.markings hs he B μ b

omit [Group G] in
/-- The discrete topology on the frame group produces the covering used to
compute original monodromy. -/
theorem projection {K : Type} [TopologicalSpace G] [DiscreteTopology G]
    (B : FiberBundleCore K X G) : IsCoveringMap B.proj :=
  FiberBundle.isCoveringMap (F := G) (E := B.Fiber)

omit [FiniteDimensional ℝ M] in
/-- For a real local system on an affine normal open, construct the actual
monodromy image and algebraize every finite quotient. The only condition on
transition functions is equivariance for right multiplication. -/
theorem ret_image [IsAffine O.X] [ConnectedSpace O.X]
    (hn : ∀ x : O.X, IsDomain (O.X.Os x) ∧ IsIntegrallyClosed (O.X.Os x))
    {K : Type} (B : FiberBundleCore K O.ratPt (M ≃ₗ[ℝ] M))
    (hr : ∀ i j x v g, B.coordChange i j x (v * g) = B.coordChange i j x v * g)
    (b : B.TotalSpace) :
    ∃ (H : Subgroup (M ≃ₗ[ℝ] M)) (σ : FundamentalGroup O.ratPt (B.proj b) →* H),
      H.FG ∧ Function.Surjective σ ∧
      (∀ γ, retDeck B (σ γ).val⁻¹ b =
        ((projection B).monodromyPerm (B.proj b) γ ⟨b,rfl⟩).val) ∧
      ∀ q : FiniteImage H, ∃ (A : SchFT ℂ) (π : A ⟶ O), Realizes σ q π := by
  have := ret_ratPt_connected O
  obtain ⟨hf,hf',ha,ho,hi,ht,h1,hm⟩ := ret_bundle_discrete B hr
  let D : Deck B.proj (retDeck B) := ⟨ha,ho,hi,ht,h1,hm⟩
  let s : O ⟶ O := 𝟙 O
  let L : O.ratPt → B.TotalSpace → B.TotalSpace := fun _ => id
  have hL : Equivariant B.proj (retDeck B) s.pt L := fun _ _ _ _ => rfl
  have hcont : Continuous (fun z : {z : O.ratPt × B.TotalSpace // B.proj z.2 = s.pt z.1} =>
      L z.val.1 z.val.2) := continuous_subtype_val.snd
  have hfg := D.ret_loopGroup_fg (T := O) hL hf hf' (s.continuous_pt _) hcont b
  have hb : Route B.proj s.pt L b b := .path (.refl _)
  obtain ⟨σ,hσ⟩ := D.close_monodromy hL hf hf' hb
  refine ⟨D.loopGroup hL b,σ,hfg,?_,hσ,?_⟩
  · have path {v w} (r : Route B.proj s.pt L v w) : Joined v w := by
      induction r with
      | path h => exact h
      | arrow _ _ _ => exact .refl _
      | symm _ ih => exact ih.symm
      | trans _ _ ih ih' => exact ih.trans ih'
    intro g
    have hj := path ((D.mem_loopGroup_iff hL b g.val⁻¹).mp
      ((D.loopGroup hL b).inv_mem g.property))
    obtain ⟨l,hl⟩ := (D.mem_pathGroup_iff hf b g.val⁻¹).mp hj
    let γ := FundamentalGroup.fromPath (.mk l)
    exact ⟨γ, Subtype.ext (inv_injective (D.free b ((hσ γ).trans hl)))⟩
  intro q
  let : TopologicalSpace q.carrier := ⊥
  let : DiscreteTopology q.carrier := ⟨rfl⟩
  obtain ⟨_,_,_,_,_,A,π,_,_,_,_,_,_,_,fin,et,surj,_,hp,⟨F⟩,_⟩ :=
    D.ret_model_of_image (src := s) (tgt := s) hL hn hf hf' (fun _ _ h => h) hcont
      (fun _ h _ hne => h.eq_univ hne) b q
  exact ⟨A,π,fin,et,surj,hp,⟨F.fiberEquiv ⟨b,rfl⟩ hb,
    fun γ z => F.monodromy hf hp ⟨b,rfl⟩ hb γ.toPath (σ γ) (hσ γ) z⟩⟩

/-- One finite quotient and one algebraic cover simultaneously supply the
separation and marking arguments of `Active.low_trivial`. The finiteness
hypothesis is stated entirely on the base, before any cover is chosen. -/
theorem ret_markings [IsAffine O.X] [ConnectedSpace O.X]
    (hn : ∀ x : O.X, IsDomain (O.X.Os x) ∧ IsIntegrallyClosed (O.X.Os x))
    {K : Type} (B : FiberBundleCore K O.ratPt (M ≃ₗ[ℝ] M))
    (hr : ∀ i j x v g, B.coordChange i j x (v * g) = B.coordChange i j x v * g)
    (b : B.TotalSpace) (m : ℕ)
    (hc : (classes (fun d : Tuples hs he (B.proj b) => d.val.2) m).Finite) :
    ∃ (H : Subgroup (M ≃ₗ[ℝ] M)) (σ : FundamentalGroup O.ratPt (B.proj b) →* H)
      (q : FiniteImage H) (A : SchFT ℂ) (π : A ⟶ O),
      H.FG ∧ Function.Surjective σ ∧
      (∀ γ, retDeck B (σ γ).val⁻¹ b =
        ((projection B).monodromyPerm (B.proj b) γ ⟨b,rfl⟩).val) ∧
      Realizes σ q π ∧ BoundaryReduction (generators hs he σ) m ∅ q ∧
      AvoidsLightWords (generators hs he σ) m q ∧ Markings hs he π (generators hs he σ) q := by
  obtain ⟨H,σ,hfg,onto,hσ,realize⟩ := ret_image hn B hr b
  obtain ⟨q,red⟩ := reduce_classes H hfg (generators hs he σ) m (classes_map σ hc) ∅ finite_empty
  obtain ⟨A,π,hπ⟩ := realize q
  exact ⟨H,σ,q,A,π,hfg,onto,hσ,hπ,red,SeparatesShortWords.light red.separates,hπ.markings hs he⟩

section Charts
variable {L : Type} {k : L → ℕ} {r : L → ℝ}
    {χ : (c : L) → ℂ × (Fin (k c) → ℂ) → O.ratPt}
    (hr : ∀ c, 0 < r c) (hχ : ∀ c, ContinuousOn (χ c) (domain (k c) (r c)))

/-- Reference torus in each given normal chart. -/
def reference (c : L) := normalTorus (hχ c) (inner _ (hr c)).property

/-- All tori of the chart have the same action up to relabelling. -/
theorem Realizes.axes {σ : FundamentalGroup O.ratPt o →* G} {π : A ⟶ O}
    (h : Realizes σ Q π) (paths : ∀ c, Path o (reference hr hχ c 1))
    (c : L) (v : ℂ × (Fin (k c) → ℂ)) (hv : v ∈ domain (k c) (r c)) :
    AxisAction π.pt (fun i => σ (basedAxes (reference hr hχ c) (paths c) i)) Q (torus (χ c) v) := by
  obtain ⟨_,_,_,hp,⟨F⟩⟩ := h
  apply AxisAction.on_torus (hχ c) hp hv (inner _ (hr c)).property
  exact F.axisAction (reference hr hχ c) (paths c) 1 (fun i => by simp)

/-- The finite-chart case of §4.3. Starting with a frame of a real local
system, the connecting paths, matrix image, quotient, algebraic model and
all the endpoint rules are constructed together. -/
theorem ret_chart_actions [IsAffine O.X] [ConnectedSpace O.X] [Finite L]
    (hn : ∀ x : O.X, IsDomain (O.X.Os x) ∧ IsIntegrallyClosed (O.X.Os x))
    {K : Type} (B : FiberBundleCore K O.ratPt (M ≃ₗ[ℝ] M))
    (hB : ∀ i j x v g, B.coordChange i j x (v * g) = B.coordChange i j x v * g)
    (b : B.TotalSpace) (m : ℕ) :
    ∃ (H : Subgroup (M ≃ₗ[ℝ] M)) (σ : FundamentalGroup O.ratPt (B.proj b) →* H)
      (paths : ∀ c, Path (B.proj b) (reference hr hχ c 1)) (q : FiniteImage H)
      (A : SchFT ℂ) (π : A ⟶ O),
      let T := fun c i => σ (basedAxes (reference hr hχ c) (paths c) i)
      H.FG ∧ Function.Surjective σ ∧
      (∀ γ, retDeck B (σ γ).val⁻¹ b =
        ((projection B).monodromyPerm (B.proj b) γ ⟨b,rfl⟩).val) ∧
      Realizes σ q π ∧ BoundaryReduction T m ∅ q ∧
      (∀ c i j, Commute (T c i) (T c j)) ∧
      ∀ c, ∀ v ∈ domain (k c) (r c), AxisAction π.pt (T c) q (torus (χ c) v) := by
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  obtain ⟨H,σ,hfg,onto,hσ,realize⟩ := ret_image hn B hB b
  let p := fun c => PathConnectedSpace.somePath (B.proj b) (reference hr hχ c 1)
  let T := fun c i => σ (basedAxes (reference hr hχ c) (p c) i)
  obtain ⟨q,red⟩ := reduce_image H hfg (complexMatrix M) (complexMatrix_injective M) T m ∅ finite_empty
  obtain ⟨A,π,hπ⟩ := realize q
  exact ⟨H,σ,p,q,A,π,hfg,onto,hσ,hπ,red,fun c i j => (basedAxes_commute _ _ _ _).map σ,
    hπ.axes hr hχ p⟩

end Charts
end Realization
end LocalSystem
end Positive.PathGeneration
