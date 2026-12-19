import DengProlongProduct

/-! # Pullback of the marked upper estimate to the full inverse divisor

The metric estimate needed on the source of a map is one-sided. In particular,
ramification indices do not multiply a presumed dual exponent less than one.
The target of the frame transport can be another analytic line, as long as the
transport also realizes the specified change of gauge.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.MetricCocycle
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false
section Frames
variable {X Y Z : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    [TopologicalSpace Z] [Plots Z]

/-- Only transport on the open locus. No behavior at a boundary is included. -/
def FramePull (a : X → Y) (L : HolLine Y) (K : HolLine X) (g : X → ℂ) : Prop :=
  ∀ u : (HolSheaf Y).Rawˣ, ∃ v : (HolSheaf X).Rawˣ,
    ∀ p : X, (L.RegAt (a p) u → K.RegAt p v) ∧ vals v.val p = g p * vals u.val (a p)

variable {a : X → Y} {b : Y → Z} {L : HolLine Z} {K : HolLine Y} {N : HolLine X}
    {g : X → ℂ} {d : Y → ℂ}

theorem FramePull.hol (a : C(X,Y)) (ha : ∀ p, HolAt a p) (K : HolLine Y) :
    FramePull a K ((HolSheaf.map a ha).lineMap K) 1 := by
  intro u
  refine ⟨Units.map (HolSheaf.map a ha).rawMap.toMonoidHom u,fun p =>
    ⟨fun hp => (HolSheaf.map a ha).regAt_lineMap (x := p) hp,?_⟩⟩
  rw [Pi.one_apply,one_mul]
  exact HolRing.Hom.value_apply (HolOs.pull a (ha p)) (u.val (a p))

theorem FramePull.comp_hol (h : FramePull b L K d) (a : C(X,Y)) (ha : ∀ p, HolAt a p) :
    FramePull (b ∘ a) L ((HolSheaf.map a ha).lineMap K) (d ∘ a) := by
  intro u
  obtain ⟨v,hv⟩ := h u
  obtain ⟨w,hw⟩ := FramePull.hol a ha K v
  refine ⟨w,fun p => ⟨fun hp => (hw p).1 ((hv _).1 hp),?_⟩⟩
  rw [(hw p).2,Pi.one_apply,one_mul]
  exact (hv _).2

theorem FramePull.isometry (a : C(X,Y)) (ha : ∀ p, HolAt a p) (K : HolLine Y)
    (g : (HolSheaf X).Rawˣ) (e : LineBundle.principal (HolSheaf X) g *
      (HolSheaf.map a ha).lineMap K = N) : FramePull a K N (vals g.val) := by
  intro u
  obtain ⟨v,hv⟩ := FramePull.hol a ha K u
  refine ⟨g * v,fun p => ⟨fun hp => ?_,?_⟩⟩
  · rw [← e,Units.val_mul]; exact LineBundle.regAt_principal_mul.mpr ((hv p).1 hp)
  · rw [Units.val_mul,map_mul,Pi.mul_apply,(hv p).2,Pi.one_apply,one_mul]
end Frames

variable {Y Z : SchFT ℂ} {μ : Z ⟶ Y} {D : Set Y.X} {A : Y.X.Line}
    {L : HolLine (Off D)} {w : Off D → ℝ} {f : Off D → ℂ}

theorem algebraic_frame_pull (μ : Z ⟶ Y) (A : Y.X.Line) :
    FramePull μ.pt (Y.holLine cxPt A) (Z.holLine cxPt (μ.hom.lineMap A)) 1 := by
  rw [Z.holLine_pull Y μ.hom (𝟙 _) (μ.over.trans (Category.comp_id _).symm)
    (Scheme.pt.pt_id cxPt)]
  exact FramePull.hol (X := Z.ratPt) (Y := Y.ratPt) ⟨μ.pt,μ.continuous_pt _⟩ μ.regAt_pt (Y.holLine cxPt A)

/-- Pullback through an arbitrary (possibly ramified) morphism. The pullback
of the prolongation need not itself be a zero-weight prolongation. -/
theorem Presents.pull_upper (hD : SNC Y.π D) (μ : Z ⟶ Y)
    {K : HolLine (Off (μ.hom ⁻¹' D))} {g : Off (μ.hom ⁻¹' D) → ℂ}
    {v : Off (μ.hom ⁻¹' D) → ℝ}
    (h : Presents D L A f (fun V u => Upper D V (length w u)))
    (j : FramePull (restrictMap μ D) L K g) (e : ∀ p, w (restrictMap μ D p) = ‖g p‖ * v p) :
    Presents (μ.hom ⁻¹' D) K (μ.hom.lineMap A) (g * (f ∘ restrictMap μ D))
      (fun V u => Upper (μ.hom ⁻¹' D) V (length v u)) := by
  intro z
  obtain ⟨U,a,u,ho,hz,ha,hu,hb⟩ := h (μ.pt z)
  obtain ⟨b,ht⟩ := algebraic_frame_pull μ A a
  obtain ⟨t,hs⟩ := j u
  refine ⟨μ.pt ⁻¹' U,b,t,ho.preimage (μ.continuous_pt _),hz,
    fun x hx => (ht x).1 (ha _ hx),fun p hp => ⟨(hs p).1 (hu (restrictMap μ D p) hp).1,?_⟩,?_⟩
  · rw [(hs p).2,(hu (restrictMap μ D p) hp).2,(ht p.val).2,Pi.one_apply,one_mul,Pi.mul_apply,mul_assoc]
    rfl
  · intro x hx hd c
    obtain ⟨a'⟩ := equation_exists hD.isCartier (μ.pt x)
    have hl : length v t = length w u ∘ restrictMap μ D := by
      funext p
      simp only [Function.comp_apply,length,(hs p).2,norm_mul,e]
      rw [mul_assoc,mul_left_comm]
    rw [hl]
    exact (hb _ hx hd a').off_pullback hD.isClosed a' c

#print axioms FramePull.hol
#print axioms FramePull.isometry
#print axioms algebraic_frame_pull
#print axioms Presents.pull_upper
end Positive.Active.Deng.MetricCocycle
end
