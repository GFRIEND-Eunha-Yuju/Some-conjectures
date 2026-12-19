import BoundaryAdapter
import OAI.NumberTheory.Transcendence.Geo.RET.Trace
import PositiveWordStep
import OAI.NumberTheory.Vojta.Geometry.LineBundle.SectionOperations

/-!
# A one-quotient criterion for the normal cover in §4

For a fixed base pair, the bigness theorem specifies a depth before the finite
image or the model upstairs is chosen. It suffices to separate nonidentity
words of *total* weight below that depth in a single image. We also give a
version for powers of ordered products which uses a lifted meridian directly.
-/

open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith Q478.External
open Filter OAI.NumberTheory.Transcendence.Geo OAI.NumberTheory.Vojta.Geometry Q478.Cover Q478.Cover.BoundaryInertia

namespace Positive
noncomputable section

set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 4200
set_option backward.isDefEq.respectTransparency false

variable {L G : Type} [Group G] {k : L → ℕ} {T : (c : L) → Fin (k c) → G}
    {Q : FiniteImage G} {m : ℕ}

section Separation

/-- Only the positive simplex of weights strictly below `m` is tested. -/
def AvoidsLightWords (T : (c : L) → Fin (k c) → G) (m : ℕ) (Q : FiniteImage G) : Prop :=
  ∀ c (a : Fin (k c) → ℕ), (∑ j, a j) < m →
    Q.map (word (T c) a) = 1 → word (T c) a = 1

theorem SeparatesShortWords.light (sep : SeparatesShortWords T m Q) :
    AvoidsLightWords T m Q := by
  intro c a ha heq
  by_contra hn
  exact ha.not_ge (depth_of_fixed sep c a hn 1 1 (by simpa [monodromyWord, word] using heq))

theorem AvoidsLightWords.depth (sep : AvoidsLightWords T m Q) {b : ℕ}
    (h : FixedWord T Q b) : m ≤ b := by
  obtain ⟨c, a, g, x, hn, hle, hx⟩ := h
  rw [mul_eq_right, map_mul, map_mul, map_inv, conj_eq_one_iff] at hx
  exact le_of_not_gt fun hb ↦ hn (sep c a (hle.trans_lt hb) hx)

/-- For arbitrary, possibly noncommuting, meridians count the cost of repeating
an ordered word. The exponent and the word length need no separate bounds. -/
def AvoidsLightPowers (T : (c : L) → Fin (k c) → G) (m : ℕ) (Q : FiniteImage G) : Prop :=
  ∀ c (a : Fin (k c) → ℕ) (e : ℕ), (∑ j, a j) * e < m →
    Q.map (word (T c) a ^ e) = 1 → word (T c) a ^ e = 1

theorem avoidsLightPowers_of_inertia (h : PreservesInertia T m Q) :
    AvoidsLightPowers T m Q := by
  intro c a e hlt heq
  by_contra hn
  exact hlt.not_ge (h.depth_of_return c a e hn 1 1 (by simpa using heq))

theorem AvoidsLightPowers.light (sep : AvoidsLightPowers T m Q) :
    AvoidsLightWords T m Q := by
  intro c a hlt heq
  simpa only [pow_one] using sep c a 1 (by simpa using hlt) (by simpa using heq)

theorem AvoidsLightWords.powers (sep : AvoidsLightWords T m Q)
    (hc : ∀ c i j, Commute (T c i) (T c j)) : AvoidsLightPowers T m Q := by
  intro c a e hlt
  rw [word_pow _ _ _ (hc c)]
  exact sep c _ (by rw [← Finset.sum_mul]; exact hlt)

/-- For a closed lift only this particular return power has to be nontrivial
before reduction. No character, commutativity, or order equality is needed. -/
theorem AvoidsLightPowers.depth (sep : AvoidsLightPowers T m Q)
    {R P : Type} [TopologicalSpace R] [TopologicalSpace P] {ρ : P → R}
    {cov : IsCoveringMap ρ} {b : ℕ} (d : MeridianLift T Q cov b)
    (hn : word (T d.c) d.a ^ d.e ≠ 1) : m ≤ b := by
  obtain ⟨z, hz⟩ := d.closed
  have hf := hz.fixed_all d.F Q.map d.g (T d.c) d.equivariant 1 1
  exact le_of_not_gt fun hlt ↦ hn (sep d.c d.a d.e (d.le.trans_lt hlt) (by simpa using hf))

end Separation

section Generic

/-- The common open in an étale diagram supplies the étale point used to build
the boundary model. No dominance or function field data enter the diagram. -/
theorem etale_point_of_common_open {C A O Z Y : SchFT ℂ}
    (v : C ⟶ A) (w : C ⟶ Z) (ρ : A ⟶ O) (j : O ⟶ Y) (μ : Z ⟶ Y)
    [Nonempty C.X] [IsOpenImmersion v.hom] [IsOpenImmersion w.hom]
    [Etale ρ.hom] [IsOpenImmersion j.hom] (square : v ≫ ρ ≫ j = w ≫ μ) :
    ∃ x, μ.hom.EtaleAt x := by
  obtain ⟨x⟩ := ‹Nonempty C.X›
  have e : v.hom ≫ ρ.hom ≫ j.hom = w.hom ≫ μ.hom := congrArg SFT.Hom.hom square
  have : Etale (w.hom ≫ μ.hom) := by
    rw [← e]
    infer_instance
  exact ⟨w.hom x, ((w.hom ≫ μ.hom).etaleAt x).of_open⟩

variable {X Y : Scheme.{0}} {μ : X ⟶ Y}

/-- The image of an étale neighbourhood contains a nonempty open. -/
theorem dominant_of_etale_point [IsIntegral Y] (he : ∃ x, μ.EtaleAt x) :
    IsDominant μ := by
  obtain ⟨x, hx⟩ := he
  obtain ⟨U, hxU, hU⟩ := hx.nhds
  have hn : (Set.range (U.ι ≫ μ)).Nonempty := ⟨_, ⟨x, hxU⟩, rfl⟩
  refine ⟨((U.ι ≫ μ).isOpenMap.isOpen_range.dense hn).mono ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨U.ι z, rfl⟩

/-- At the generic point, étaleness gives an essentially finite type formally
unramified extension of fields, hence a finite extension. -/
theorem finite_mapFn_of_etale_point [IsIntegral X] [IsIntegral Y] [IsDominant μ]
    (he : ∃ x, μ.EtaleAt x) :
    letI := μ.mapFn.toAlgebra
    Module.Finite Y.Fn X.Fn := by
  obtain ⟨x, hx⟩ := he
  have hg : μ.EtaleAt (genericPoint X) := by
    obtain ⟨V, hv, hop, hxV⟩ := mem_nhds_iff.mp hx.eventually
    exact hv ((genericPoint_specializes x).mem_open hop hxV)
  have aux (y : Y) (hy : y = genericPoint Y) (φ : Y.Os y →+* X.Fn)
      (hφ : ∀ a, μ.mapFn (Y.toFn y a) = φ a)
      (ft : φ.EssFiniteType) (hu : φ.FormallyUnramified) :
      μ.mapFn.EssFiniteType ∧ μ.mapFn.FormallyUnramified := by
    subst y
    have e : μ.mapFn = φ := RingHom.ext fun a ↦ (congrArg μ.mapFn (Y.toFn_genericPoint a)).symm.trans (hφ a)
    rw [e]
    exact ⟨ft, hu⟩
  have h := aux _ μ.genericPoint_map (μ.mapOs (genericPoint X))
    (fun a ↦ (μ.mapFn_toFn _ a).trans (X.toFn_genericPoint _))
    hg.fpAt.essFiniteType hg.formal.formallyUnramified
  let := μ.mapFn.toAlgebra
  have : Algebra.EssFiniteType Y.Fn X.Fn := h.1
  have : Algebra.FormallyUnramified Y.Fn X.Fn := h.2
  exact Algebra.FormallyUnramified.finite_of_free Y.Fn X.Fn

end Generic

section Depth

/-- Passing from the least intrinsic order to the ramification ideal does not
require the reduced divisor to have any components. -/
theorem ideal_of_least_order {X Y : Scheme.{0}} [CompactSpace X] {μ : X ⟶ Y}
    {π : Y ⟶ Sp ℂ} {E : Set Y} (h : NC π E) (hs : SNC (μ ≫ π) (μ ⁻¹' E))
    (hle : ∀ r, IsLeast (boundaryOrders μ E) r → m ≤ r) :
    (boundaryIdeal E).comap μ ≤ boundaryIdeal (μ ⁻¹' E) ^ m := by
  obtain ⟨n, I, b, hi, hir, hu, _, he⟩ := boundary_multiplicities μ h hs
  apply ram_ideal_of_multiplicity μ hi hu he
  intro i
  have mem : b i ∈ boundaryOrders μ E := (boundaryOrders_eq_range hi hir hu he).ge ⟨i, rfl⟩
  exact (hle _ ⟨Nat.sInf_mem ⟨_, mem⟩, fun _ h' ↦ Nat.sInf_le h'⟩).trans (Nat.sInf_le mem)

variable {S : Scheme.{0}} {D : Atlas S} {W N : SchFT ℂ}
    {p : N ⟶ W} {a : W.X ⟶ D.U} {U : W.X.Opens} {Y : SchFT ℂ} {E : Set Y.X}

/-- One image suffices, with a condition just on the kernel on the simplex. -/
theorem ramified_of_light_word (h : NC Y.π E) (sep : AvoidsLightWords T m Q)
    (ho : WordOpen (D := D) p a U Y E T Q) : RamifiedOpen (D := D) p a U Y E m := by
  obtain ⟨V, B, A, C, Z, q, i, f, v, w, μ, hz, hμ, hy, hq, he, hi, hu, hf, ha, hv, hw, hd,
    hp, hpos, halg, hs, het, hx, hfix⟩ := ho
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  exact ⟨V, B, A, C, Z, q, i, f, v, w, μ, hz, hμ, hy, hq, he, hi, hu, hf, ha, hv, hw, hd,
    hp, hpos, halg, hs, het, hx, ideal_of_least_order h hs fun r hr ↦
      sep.depth ((fixedBoundary_iff_least h hs).mp hfix r hr)⟩

/-- A single model at the depth of the base pair suffices for bigness. -/
theorem cover_at_boundaryDepth [Smooth Y.π] [IsIntegral Y.X]
    (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (ho : RamifiedOpen (D := D) p a U Y E (boundaryDepth h hb)) :
    CoverOnNormal (D := D) W N p a U := by
  have := QuasiCompact.compactSpace_of_compactSpace Y.π
  have := quasiSeparatedSpace_of_quasiSeparated Y.π
  obtain ⟨V, B, A, C, Z, q, i, f, v, w, μ, hz, hμ, _, hq, he, hi, hu, hf, ha, hv, hw, hd,
    hp, hpos, halg, hs, het, hx, hram⟩ := ho
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := quasiSeparatedSpace_of_quasiSeparated Z.π
  have hbig := (eventually_big_ram h hb).exists.choose_spec.2 μ.hom halg hs het hx hram
  have hsm := hs.smooth
  have hzsm : Smooth Z.π := μ.over ▸ hsm
  have hbZ : Big (canonical Z.π) := by
    have aux (π : Z.X ⟶ Sp ℂ) [Smooth π] (e : π = Z.π) (b : Big (canonical π)) :
        Big (canonical Z.π) := by subst π; exact b
    exact aux _ μ.over hbig
  exact common_open (D := D) p a U q i hu f ha v w hpos hbZ

/-- The quotient can be chosen by the geometric construction. No linearity
or finite generation is required once this image is supplied. -/
theorem cover_of_light_word [Smooth Y.π] [IsIntegral Y.X]
    (h : NC Y.π E) (hb : Big (logCanonical Y.π E))
    (sep : AvoidsLightWords T (boundaryDepth h hb) Q)
    (ho : WordOpen (D := D) p a U Y E T Q) : CoverOnNormal (D := D) W N p a U :=
  cover_at_boundaryDepth h hb (ramified_of_light_word h sep ho)

/-- Geometric input before any monodromy calculation. In particular, the overlap
need only be nonempty. The map to the base pair needs one étale point. -/
structure BoundaryModel (p : N ⟶ W) (a : W.X ⟶ D.U) (U : W.X.Opens)
    (Y : SchFT ℂ) (E : Set Y.X) where
  V : SchFT ℂ
  B : SchFT ℂ
  A : SchFT ℂ
  C : SchFT ℂ
  Z : SchFT ℂ
  q : V ⟶ N
  i : B ⟶ V
  f : B ⟶ A
  v : C ⟶ A
  w : C ⟶ Z
  μ : Z ⟶ Y
  integral : IsIntegral Z.X
  finite : IsFinite q.hom
  etale : Etale q.hom
  openB : IsOpenImmersion i.hom
  overU : Set.range (i ≫ q ≫ p).hom ⊆ Set.range U.ι
  surj : Surjective f.hom
  action : HasAction D ((i ≫ q ≫ p).hom ≫ a) f.hom
  openA : IsOpenImmersion v.hom
  openZ : IsOpenImmersion w.hom
  overlap : Nonempty C.X
  projective : IsProjective Z.π
  dim : 0 < topologicalKrullDim Z.X
  snc : SNC (μ.hom ≫ Y.π) (μ.hom ⁻¹' E)
  etalePoint : ∃ x, μ.hom.EtaleAt x

namespace BoundaryModel

variable [IsIntegral Y.X] (M : BoundaryModel (D := D) p a U Y E)

private theorem wordOpen_of_least (h : NC Y.π E)
    (hl : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r → FixedWord T Q r) :
    WordOpen (D := D) p a U Y E T Q := by
  have := M.integral
  have := M.projective
  have := M.openZ
  have := M.overlap
  have hμ := dominant_of_etale_point M.etalePoint
  have hd : IsDominant M.w.hom :=
    ⟨M.w.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := QuasiCompact.compactSpace_of_compactSpace M.Z.π
  refine ⟨M.V, M.B, M.A, M.C, M.Z, M.q, M.i, M.f, M.v, M.w, M.μ, M.integral, hμ,
    inferInstance, M.finite, M.etale, M.openB, M.overU, M.surj, M.action, M.openA,
    M.openZ, hd, M.projective, M.dim, ?_, M.snc, M.etalePoint, exists_off_snc M.snc,
    (fixedBoundary_iff_least h M.snc).mpr hl⟩
  let := M.μ.hom.mapFn.toAlgebra
  have := finite_mapFn_of_etale_point M.etalePoint
  exact Algebra.IsAlgebraic.of_finite _ _

/-- A single monomial transverse path with nontrivial *expanded* word suffices
for `WordOpen`. This allows finite-order words and requires no character. -/
theorem wordOpen_of_monomial (h : NC Y.π E)
    {R P H : Type} [TopologicalSpace R] [TopologicalSpace P] [Group H] [MulAction H P]
    {ρ : P → R} {hp : IsQuotientCoveringMap ρ H}
    (hl : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
      ∃ d : MonomialData.{0,0,0,0,0,0,0} T Q hp r,
        word (T d.c) (fun i ↦ d.a i * d.e) ≠ 1) :
    WordOpen (D := D) p a U Y E T Q := by
  apply M.wordOpen_of_least h
  intro r hr
  obtain ⟨d, hn⟩ := hl r hr
  refine ⟨d.c, fun i ↦ d.a i * d.e, 1, 1, hn, ?_, d.fixed_all 1 1⟩
  rw [← Finset.sum_mul]
  exact d.le

/-- A direct route to ramification for powers of noncommuting ordered products.
Only a single return upstairs and nontriviality downstairs enter the test. -/
theorem ramified_of_meridian (h : NC Y.π E) (sep : AvoidsLightPowers T m Q)
    (hl : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
      ∃ (R P : Type) (_ : TopologicalSpace R) (_ : TopologicalSpace P)
        (ρ : P → R) (cov : IsCoveringMap ρ) (d : MeridianLift T Q cov r),
        word (T d.c) d.a ^ d.e ≠ 1) :
    RamifiedOpen (D := D) p a U Y E m := by
  have := M.integral
  have := M.projective
  have := M.openZ
  have := M.overlap
  have hμ := dominant_of_etale_point M.etalePoint
  have hd : IsDominant M.w.hom :=
    ⟨M.w.hom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := QuasiCompact.compactSpace_of_compactSpace M.Z.π
  refine ⟨M.V, M.B, M.A, M.C, M.Z, M.q, M.i, M.f, M.v, M.w, M.μ, M.integral, hμ,
    inferInstance, M.finite, M.etale, M.openB, M.overU, M.surj, M.action, M.openA,
    M.openZ, hd, M.projective, M.dim, ?_, M.snc, M.etalePoint, exists_off_snc M.snc,
    ideal_of_least_order h M.snc ?_⟩
  · let := M.μ.hom.mapFn.toAlgebra
    have := finite_mapFn_of_etale_point M.etalePoint
    exact Algebra.IsAlgebraic.of_finite _ _
  · intro r hr
    obtain ⟨_, _, _, _, _, _, d, hn⟩ := hl r hr
    exact sep.depth d hn

/-- Paths on the common open and on the actual finite étale component `A`.
The formula is measured in `Y` after mapping the transverse loop through `Z`.
The labels of the endpoints of the lifted axes specify the generators. -/
structure TransversePath (M : BoundaryModel (D := D) p a U Y E)
    (T : (c : L) → Fin (k c) → G) (Q : FiniteImage G) (r : ℕ) where
  O : SchFT ℂ
  j : O ⟶ Y
  ρ : M.A ⟶ O
  openBase : IsOpenImmersion j.hom
  finite : IsFinite ρ.hom
  etale : Etale ρ.hom
  square : M.v ≫ ρ ≫ j = M.w ≫ M.μ
  B : Type
  [groupB : CommGroup B]
  [topB : TopologicalSpace B]
  [contB : IsTopologicalGroup B]
  H : Type
  [topH : TopologicalSpace H]
  [scH : SimplyConnectedSpace H]
  c : L
  a : Fin (k c) → ℕ
  e : ℕ
  le : (∑ i, a i) * e ≤ r
  f : C(H × (Fin (k c) → B), O.ratPt)
  u : H
  η : Path u u
  γ : Path (1 : B) 1
  z : M.C.ratPt
  δ : Path z z
  formula : ∀ t, M.μ.pt (M.w.pt (δ t)) = j.pt (f (η t, fun i ↦ γ t ^ (a i * e)))
  g : G
  F : ((ρ.pt : M.A.ratPt → O.ratPt) ⁻¹' {f (u, 1)}) → Q.carrier
  axis : ∀ i x, ∃ (y : (ρ.pt : M.A.ratPt → O.ratPt) ⁻¹' {f (u, 1)})
    (l : Path x.val y.val), (∀ t, ρ.pt (l t) = f (u, fun s ↦ if s = i then γ t else 1)) ∧
      F y = Q.map (g * T c i * g⁻¹) * F x

namespace TransversePath

omit [IsIntegral Y.X]

attribute [local instance] groupB topB contB topH scH

variable {M} {r : ℕ} (d : TransversePath M T Q r)

theorem covering : IsCoveringMap (d.ρ.pt : M.A.ratPt → d.O.ratPt) := by
  have := d.finite
  have := d.etale
  exact d.ρ.finCovering_pt.covering

/-- Lift the projected loop in the algebraic cover and compute the action of
individual axes using path endpoints. -/
def toLift : MeridianLift T Q d.covering r where
  c := d.c
  a := d.a
  e := d.e
  le := d.le
  x := d.f (d.u, 1)
  L := meridians d.f d.u d.γ
  F := d.F
  g := d.g
  equivariant i x := by
    obtain ⟨y, l, hl, hy⟩ := d.axis i x
    have e : d.covering.monodromy (meridians d.f d.u d.γ i).toPath x = y := by
      apply d.covering.monodromy_eq_of_map_eq (.mk l)
      let f' : C((Fin (k d.c) → d.B), d.O.ratPt) := d.f.comp ⟨fun v ↦ (d.u, v), by fun_prop⟩
      have eq : l.map d.covering.continuous =
          ((loopPath (axisLoop d.γ i)).map f'.continuous).cast x.property y.property :=
        Path.ext (funext hl)
      exact congrArg Path.Homotopic.Quotient.mk eq
    exact (congrArg d.F e).trans hy
  closed := by
    have := d.openBase
    apply closedLift_monomial d.covering d.f d.η d.γ d.a d.e
      (d.δ.map (M.v.continuous_pt _))
    intro t
    apply (d.j.isOpenEmbedding_pt _).injective
    change d.j.pt (d.ρ.pt (M.v.pt (d.δ t))) = _
    have e := congrArg (fun l : M.C ⟶ Y ↦ l.pt (d.δ t)) d.square
    simpa only [SFT.pt_comp] using e.trans (d.formula t)

/-- Commutation is proved for the topological axes only. The original transport
matrices can be noncommuting. -/
theorem fixedWord (hn : word (T d.c) (fun i ↦ d.a i * d.e) ≠ 1) : FixedWord T Q r := by
  obtain ⟨x, hx⟩ := d.toLift.closed
  change ClosedLift d.covering (word (meridians d.f d.u d.γ) d.a ^ d.e) x at hx
  rw [word_pow _ _ _ (meridians_commute d.f d.u d.γ)] at hx
  have h : ClosedLift d.covering
      (word (meridians d.f d.u d.γ) (fun i ↦ d.a i * d.e) ^ 1) x := by rwa [pow_one]
  have hf := h.fixed_all d.F Q.map d.g (T d.c) d.toLift.equivariant 1 1
  rw [pow_one] at hf
  refine ⟨d.c, fun i ↦ d.a i * d.e, 1, 1, hn, ?_, hf⟩
  rw [← Finset.sum_mul]
  exact d.le

end TransversePath

/-- The algebraic common-open diagram and one transverse path at minimum order
supply the upstream word witness for the chosen image. -/
theorem wordOpen_of_transverse (h : NC Y.π E)
    (hl : ∀ r, IsLeast (boundaryOrders M.μ.hom E) r →
      ∃ d : TransversePath M T Q r, word (T d.c) (fun i ↦ d.a i * d.e) ≠ 1) :
    WordOpen (D := D) p a U Y E T Q := by
  apply M.wordOpen_of_least h
  intro r hr
  obtain ⟨d, hn⟩ := hl r hr
  exact d.fixedWord hn

end BoundaryModel
end Depth

#print axioms SeparatesShortWords.light
#print axioms AvoidsLightWords.depth
#print axioms avoidsLightPowers_of_inertia
#print axioms AvoidsLightPowers.light
#print axioms AvoidsLightWords.powers
#print axioms AvoidsLightPowers.depth
#print axioms etale_point_of_common_open
#print axioms dominant_of_etale_point
#print axioms finite_mapFn_of_etale_point
#print axioms ideal_of_least_order
#print axioms ramified_of_light_word
#print axioms cover_at_boundaryDepth
#print axioms cover_of_light_word
#print axioms BoundaryModel.wordOpen_of_monomial
#print axioms BoundaryModel.ramified_of_meridian
#print axioms BoundaryModel.TransversePath.covering
#print axioms BoundaryModel.TransversePath.toLift
#print axioms BoundaryModel.TransversePath.fixedWord
#print axioms BoundaryModel.wordOpen_of_transverse

end
end Positive
