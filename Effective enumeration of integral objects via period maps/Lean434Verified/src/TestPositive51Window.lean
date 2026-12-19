import TestPositive51

/-! # Window frames at arbitrary smooth centres

Pull the horizontal branch on a smooth test back to an open component of
our finite window. The connected overlap theorem compares it germ by germ
with the chosen frame there, including around a contracted fibre. No
finiteness or discreteness on that smooth test is needed.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open Filter Set Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Twelve.PeriodFrames Q478.Hodge
open Q478.Res Q478.Res.Glue Q478.Hodge.PeriodTransport
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Positive.Resolved Positive.OrderComparison Positive.Active.LogPullback
open Positive.PathGeneration.LocalSystem
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] discreteGL discreteGL_spec WindowCompletion.sm
  WindowCompletion.integral WindowCompletion.proj WindowCompletion.inc
  FinitePatch.irr FinitePatch.sm FinitePatch.qp FinitePatch.smT FinitePatch.inc
open Positive.ResolutionAnalytic Positive.ResolutionGerms TopologicalSpace Positive.Whole
open scoped TensorProduct
namespace Positive.TheoremSix.Isolated.Positive51
open Normal46 FlagIsometry PeriodDomainInput Q478.Hodge.HodgeGrading
local notation "s₀" => Sp.pt (RingHom.id ℂ)

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {W : Type} [AddCommGroup W] [Module ℝ W] {D : Data W}
    {b : (ℂ ⊗[ℝ] W) ≃ₗ[ℂ] V} {Γ : Subgroup (W ≃ₗ[ℝ] W)} [Countable Γ]
    {hΓ : Γ ≤ realIsometries D.Q}
    {R : Atlas (Sp ℂ)} {J : ComplexAtlas R} {period : J.obj.ratPt → Set (D.Domain b)}
    {Z : Scheme.{0}} {i : Z ⟶ J.reduced.obj.X} [IsOpenImmersion i]
    {L : Resolution.Model (i ≫ J.reduced.obj.π)} {r : L.Y ⟶ J.reduced.obj.X}

omit [FiniteDimensional ℂ V] in
private theorem horizontal_pull {M : Model V} {X Y : Scheme.{0}} {π : X ⟶ Sp ℂ}
    {ρ : Y ⟶ Sp ℂ} [Smooth π] {F : ρ.An s₀ → Flag M} {U : Set (ρ.An s₀)}
    (hf : HorizontalInCharts F U) (j : X ⟶ Y) (wj : j ≫ ρ = π) :
    HorizontalInCharts (F ∘ j.an wj) (j.an wj ⁻¹' U) := by
  intro z hz
  obtain ⟨c,hc⟩ := (π.smoothAt z.val.support).hasDim_an (x := z)
  refine ⟨_,c,hc,?_⟩
  have ha : (j.an wj ∘ c.symm) (c z) ∈ U := by rw [Function.comp_apply,c.left_inv hc]; exact hz
  obtain ⟨_,d,hd,h⟩ := hf _ ha
  have hψ : HolAt (j.an wj ∘ c.symm) (c z) := (j.regAt_an wj _).comp (c.symm_regAt (c.map_source hc))
  apply (h.comp (φ := d ∘ (j.an wj ∘ c.symm)) (z := c z) ((d.regAt hd).comp hψ).analyticAt).congr
  filter_upwards [hψ.continuousAt.eventually (d.eventually_left_inv hd)] with t ht
  exact congrArg (fun x ↦ (F x).fil) ht

omit [FiniteDimensional ℂ V] in
private theorem horizontal_frame {M : Model V} {T : SchFT ℂ} [Smooth T.π]
    {A : Set T.ratPt} {q : T.ratPt → Flag M} (hq : ChartHorizontal A q) :
    HorizontalInCharts q A := by
  intro z hz
  obtain ⟨c,hc⟩ := (T.π.smoothAt z.val.support).hasDim_an (x := z)
  exact ⟨_,c,hc,hq c (c z) (c.map_source hc) (by rwa [c.left_inv hc])⟩

/-- A neighbourhood of *each* point of the smooth test simultaneously
kills the full return of all loops in its window, not just small circles
in a fixed frame chart. The test map may contract whole divisors. -/
theorem fixed_near_test [IsAffine R.U]
    (dim : topologicalKrullDim ↥((J.reduced.obj.π.smoothLocus : Set J.reduced.obj.X)ᶜ) ≤ 0)
    (hr : L.Resolves i J.reduced.obj.π r) (hi : DenseRange i)
    (hl : Pure.AfterResolution D b Γ hΓ ((period ∘ J.objPoints) ∘ r.an hr.over))
    (P : ImmersedPatch J) {N : Scheme.{0}} {ρ : N ⟶ Sp ℂ} [Smooth ρ]
    (q : N ⟶ P.J.obj.X) (wq : q ≫ P.J.obj.π = ρ)
    {C : SchFT ℂ} (e : C ⟶ P.patch.T) [IsOpenImmersion e.hom]
    (j : C.X ⟶ N) (wj : j ≫ ρ = C.π) (sq : j ≫ q = (e ≫ P.patch.v).hom) :
    letI := D.flagAction b Γ hΓ
    letI := finiteDimensional_real b
    ∀ {K : ∀ x : P.patch.T.ratPt, LiftGerm (Flag (D.model b)) x}
      (F : SelectedFrame (J₀ := openComplex P.patch) Γ W K (𝟙 (openComplex P.patch).obj) (onOpen P.patch)),
      (∀ x y, y ∈ F.A x → MulAction.orbit Γ (F.q x y) =
        Subtype.val '' period (P.f.pt (P.patch.v.pt y))) →
      ∀ y : ρ.An s₀, ∃ U : Set (ρ.An s₀), IsOpen U ∧ y ∈ U ∧
        ∀ {x : P.patch.T.ratPt} (p : Path x x), (∀ t, ∃ z : C.ratPt, e.pt z = p t ∧ j.an wj z ∈ U) →
          F.B.FixedLoop F.C.covering F.C.laws (.mk (p.map F.B.etale.continuous)) := by
  let := D.flagAction b Γ hΓ
  let := finiteDimensional_real b
  intro K F eq y
  have up := pure_on_node_test (I := P.J) dim hr hi hl P.f q wq
  obtain ⟨U,ho,hy,w,hor,proj⟩ := up.flags y
  refine ⟨U,ho,hy,?_⟩
  intro x p hp
  have : Smooth C.π := by rw [← e.over]; infer_instance
  have := ret_ratPt_locallyPathConnected C
  have : Nonempty C.ratPt := ⟨(hp 0).choose⟩
  have emb := e.isOpenEmbedding_pt s₀
  have hm : Prescribed.Translates Γ (D.model b) :=
    Prescribed.translates_action (complexRep b Γ) (iso_of_polarization b D.Q
      (Complex.I ^ D.weight) (D.form b) (subgroup_preserves D.Q Γ hΓ))
  apply F.fixed_of_branch p (w ∘ j.an wj ∘ Function.invFun e.pt)
  intro t
  obtain ⟨z,ez,hz⟩ := hp t
  have obj : F.B.obj (p t) = e.pt z := by
    rw [F.obj,← ez]; exact SFT.pt_id _
  erw [obj]
  obtain ⟨O,⟨hop,hzo,hc⟩,hs⟩ := (LocallyConnectedSpace.open_connected_basis z).mem_iff.mp
    (((ho.preimage (j.continuous_an wj)).inter
      ((F.opened (e.pt z)).preimage emb.continuous)).mem_nhds ⟨hz,F.mem _⟩)
  have H := horizontal_pull hor j wj
  have G := horizontal_pull (horizontal_frame (T := P.patch.T) (F.horizontal (e.pt z))) e.hom e.over
  obtain ⟨g,hg⟩ := Prescribed.overlap (F := w ∘ j.an wj) (G := F.q (e.pt z) ∘ e.pt)
    hm hop hc (fun u hu ↦ H u (hs hu).1) (fun u hu ↦ G u (hs hu).2) (by
      intro u hu
      rw [Function.comp_apply,proj _ (hs hu).1,Function.comp_apply,eq _ _ (hs hu).2]
      have qa : q.an wq (j.an wj u) = P.patch.v.pt (e.pt u) := by
        apply Subtype.ext
        change q.pt (j.pt u.val) = P.patch.v.hom.pt (e.hom.pt u.val)
        rw [← Scheme.pt.pt_comp,sq,← Scheme.pt.pt_comp]; rfl
      simp only [Function.comp_apply,qa])
  refine ⟨g,?_⟩
  rw [← emb.map_nhds_eq z,eventually_map]
  filter_upwards [hop.eventually_mem hzo] with u hu
  simp only [Function.comp_apply,Function.leftInverse_invFun emb.injective u]
  exact (hg hu).symm

#print axioms fixed_near_test
end Positive.TheoremSix.Isolated.Positive51
