import TestKlt50Smooth

/-! # Changing the prescribed resolution, even locally on a singular base

Resolve a graph on the *other* smooth source. Its projection to that source
is handled by the smooth-base theorem. The target resolution is the original
one, and the two good opens need not coincide. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Filter
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open Q478.Res Q478.Res.Glue Positive.ResolutionGerms Positive.ResolutionAnalytic
open private project_resolution from ResolutionGlue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 650000
set_option synthInstance.maxSize 7800
namespace Positive.TheoremSix.Comparison50
variable {X I : Scheme.{0}} {π : X ⟶ Sp ℂ} {i : I ⟶ X} [IsOpenImmersion i]
    {u : I ⟶ Sp ℂ} {P : Resolution.Model u} {p : P.Y ⟶ X} {s : (Sp ℂ).pt ℂ}

/-- Graph closure over the smooth source rather than the base. The base X
need not be quasi-projective or separated. -/
private theorem graph (hp : P.Resolves i π p) {Y : Scheme.{0}} (r : Y ⟶ X)
    (σ : Y ⟶ Sp ℂ) [Smooth σ] [IsQuasiProjective σ] :
    ∃ (N : Resolution.Model (pullback.snd i r ≫ σ)) (t : N.Y ⟶ Y) (d : N.Y ⟶ P.Y),
      N.Resolves (pullback.snd i r) σ t ∧ d ≫ p = t ≫ r := by
  have := hp.projective
  let k := pullback.fst i r
  let l := pullback.snd i r
  have sq : IsPullback (k ≫ P.j) (𝟙 _) p (l ≫ r) := by
    have h := (IsPullback.id_vert k).paste_horiz hp.isPullback
    rwa [show k ≫ i = l ≫ r from pullback.condition] at h
  let g := pullback.lift (k ≫ P.j) l (sq.w.trans (Category.id_comp _))
  have cart : IsPullback g (𝟙 _) (pullback.snd p r) l := by
    refine IsPullback.of_right ?_ (by rw [Category.id_comp]; exact pullback.lift_snd ..)
      (IsPullback.of_hasPullback p r)
    rw [show g ≫ pullback.fst p r = k ≫ P.j from pullback.lift_fst ..]
    exact sq
  have : IsOpenImmersion g := MorphismProperty.of_isPullback cart.flip inferInstance
  have := IsProjective.isQuasiProjective (pullback.snd p r)
  have eg : g ≫ pullback.snd p r ≫ σ = l ≫ σ := by
    rw [← Category.assoc,cart.w,Category.id_comp]
  obtain ⟨_,_,N,c,_,_,hc⟩ := resolve_reduced_closure g (pullback.snd p r ≫ σ) eg inferInstance
  let m := c ≫ g.imageι
  exact ⟨N,m ≫ pullback.snd p r,m ≫ pullback.fst p r,project_resolution hc cart rfl,
    by rw [Category.assoc m _ p,Category.assoc m _ r,pullback.condition]⟩

private theorem injective_comp {T U V : Type} [TopologicalSpace T] [TopologicalSpace U]
    [TopologicalSpace V] (r : C(T,U)) (q : C(U,V))
    (hr : ∀ z, Function.Injective (FundamentalGroup.map r z))
    (hq : ∀ y, Function.Injective (FundamentalGroup.map q y)) (z : T) :
    Function.Injective (FundamentalGroup.map (q.comp r) z) := by
  intro γ δ h
  apply hr z
  apply hq (r z)
  change γ.toPath.map (q.comp r) = δ.toPath.map (q.comp r) at h
  rw [Path.Homotopic.Quotient.map_comp,Path.Homotopic.Quotient.map_comp] at h
  exact h

variable [LocallyOfFiniteType π]
    {A L : Scheme.{0}} {ρ : A ⟶ Sp ℂ} {l : L ⟶ A} [IsOpenImmersion l]
    {v : L ⟶ Sp ℂ} {Q : Resolution.Model v} {q : Q.Y ⟶ A}

/-- At a point in any open immersion one may test a different resolution of
that open. No relation between the two models or their good opens is input. -/
theorem fibre_of_local_model (hp : P.Resolves i π p) (hd : DenseRange i)
    (j : A ⟶ X) [IsOpenImmersion j] (w : j ≫ π = ρ) (x : π.An s) (hx : x.val.support ∈ range j)
    (hq : Q.Resolves l ρ q) (hl : DenseRange l) (cmp : ExceptionalComparison l hq.over s) :
    _root_.IsConnected (p.an hp.over ⁻¹' {x}) ∧ VanishingLoops (p.an hp.over ⁻¹' {x}) := by
  subst ρ
  let r := q ≫ j
  have dense : DenseRange (pullback.snd i r) := by
    rw [DenseRange,IsOpenImmersion.range_pullbackSnd]
    refine Q.dense.dense_of_mapsTo Q.j.continuous
      ((show Dense (range i) from hd).preimage (l ≫ j).isOpenMap) ?_
    intro z hz
    change r (Q.j z) ∈ range i
    rw [← Scheme.Hom.comp_apply,show Q.j ≫ r = l ≫ j by unfold r; rw [← Category.assoc,hq.comm]]
    exact hz
  obtain ⟨N,t,d,ht,sq⟩ := graph hp r Q.π
  have wd : d ≫ P.π = N.π := by
    rw [← hp.over,← Category.assoc,sq,Category.assoc]
    unfold r
    rw [Category.assoc,hq.over,ht.over]
  let e : C(N.π.An s,P.π.An s) := ⟨d.an wd,d.continuous_an wd⟩
  let b : C(N.π.An s,Q.π.An s) := ⟨t.an ht.over,t.continuous_an ht.over⟩
  let c : C(Q.π.An s,(j ≫ π).An s) := ⟨q.an hq.over,q.continuous_an hq.over⟩
  have := smooth_lpc N.π s
  obtain ⟨_,_,pr,_,_,_⟩ := analytic_resolution ht s dense
  obtain ⟨_,_,pq,sur,inj,_⟩ := analytic_resolution hq s hl
  have hb (z : Q.π.An s) := smooth_fibre ht dense z (by
    rw [Scheme.Hom.smoothLocus_eq_top_iff.mpr (inferInstance : Smooth Q.π)]; trivial)
  have hc := (exceptionalComparison_iff_fibre_loops hq hl).mp cmp
  have cc (a : (j ≫ π).An s) : _root_.IsConnected (c ⁻¹' {a}) := by
    by_cases ha : a ∈ locus l (j ≫ π) s
    · have ss : (c ⁻¹' {a}).Subsingleton := by
        have hi := inj.mono (preimage_mono (singleton_subset_iff.mpr ha))
        exact fun _ hu _ hv ↦ hi hu hv (subsingleton_singleton hu hv)
      exact ⟨sur a,ss.isPreconnected⟩
    exact (hc a ha).1
  have ci := resolution_injective_of_fibre_loops hq hl hc
  have bi := resolution_injective_of_fibre_loops (s := s) ht dense (fun z _ ↦ hb z)
  refine dominated_window hp hd j x hx e (c.comp b) ?_ (pq.comp pr)
    (fun a ↦ connected_resolution_preimage b _ pr.isClosedMap (cc a) (fun z _ ↦ (hb z).1))
    (injective_comp b c bi ci)
  intro z
  apply Subtype.ext
  change p.pt (d.pt z.val) = j.pt (q.pt (t.pt z.val))
  rw [← Scheme.pt.pt_comp,← Scheme.pt.pt_comp q j,← Scheme.pt.pt_comp,sq]

/-- The full exceptional comparison is independent of both the resolution
and the dense open it resolves. The base may be singular and nonnormal. -/
theorem comparison_independent {L : Scheme.{0}} {l : L ⟶ X} [IsOpenImmersion l]
    {v : L ⟶ Sp ℂ} {Q : Resolution.Model v} {q : Q.Y ⟶ X}
    (hp : P.Resolves i π p) (hd : DenseRange i) (hq : Q.Resolves l π q) (hl : DenseRange l) :
    ExceptionalComparison i hp.over s ↔ ExceptionalComparison l hq.over s := by
  constructor
  · intro cmp
    exact (exceptionalComparison_iff_fibre_loops hq hl).mpr fun x _ ↦
      fibre_of_local_model hq hl (𝟙 X) (Category.id_comp π) x ⟨x.val.support,rfl⟩ hp hd cmp
  · intro cmp
    exact (exceptionalComparison_iff_fibre_loops hp hd).mpr fun x _ ↦
      fibre_of_local_model hp hd (𝟙 X) (Category.id_comp π) x ⟨x.val.support,rfl⟩ hq hl cmp

#print axioms fibre_of_local_model
#print axioms comparison_independent
end Positive.TheoremSix.Comparison50
