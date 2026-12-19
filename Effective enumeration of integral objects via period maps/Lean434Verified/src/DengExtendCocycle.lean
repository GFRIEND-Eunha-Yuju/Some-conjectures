import DengAnalyticLine
import DengHolCocycle
import DengSNCAtlas
import DengHolomorphicFrame

/-! # Extending transition functions over a reduced SNC divisor

No individual frame is presumed to extend over the divisor. We use only
punctured changes of frame in charts covering the entire model. A bound
strictly below pole order one, allowed to depend on the point, suffices on
each ordered overlap. The cocycle identities and invertibility *at* crossings
are consequences, not inputs. In particular, no choice of an extension of
the fibre metric is made here.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 6500
set_option backward.isDefEq.respectTransparency false
universe u
namespace ExtendCocycle
variable {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {I : Type u}

/-- A single strictly sub-polar bound on the punctured neighbourhood. -/
def BelowPole (D : Set Y.X) (U : Set Y.ratPt) (f : Off D → ℂ) : Prop :=
  ∀ y ∈ U, ∀ a : Equation D y, ∃ ε C : ℝ, ε < 1 ∧ 0 < C ∧
    ∀ᶠ p in punctOn D y U, ‖f p.val‖ ≤ C * a.radius p.val.val ^ (-ε)

/-- Removal on the original open, with an ambient representative. -/
theorem extend (hD : SNC Y.π D) (ho : IsOpen U) {f : Off D → ℂ}
    (hf : ∀ p, p.val ∈ U → HolAt f p) (hb : BelowPole D U f) :
    ∃ g : Y.ratPt → ℂ, (∀ y ∈ U, HolAt g y) ∧ ∀ p : Off D, p.val ∈ U → g p.val = f p := by
  classical
  have H (y : Y.ratPt) (hy : y ∈ U) :
      ∃! b : HolOs y, ∀ᶠ p in punctOn D y U, b.rep p.val.val = f p.val := by
    apply existsUnique_offOn_snc (f := fun p : OffOn D U => f p.val) hD ho hy _ (hb y hy)
    exact Eventually.of_forall fun p => (hf p.val p.property).comp regAt_subtype_val
  choose b h using fun y hy => (H y hy).exists
  let g (y : Y.ratPt) := if hy : y ∈ U then (b y hy).rep y else (0 : ℂ)
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    let F := (b y hy).rep
    have he : ∀ᶠ z in 𝓝 y, ∀ᶠ p in punctOn D z U, F p.val.val = f p.val := by
      have e : ∀ᶠ p in punctOn D y U, F p.val.val = f p.val := h y hy
      simp only [punctOn,punct,comap_comap,away,eventually_comap] at e ⊢
      exact eventually_nhds_nhdsWithin.mpr e
    have hr : HolAt F y := (b y hy).holAt_rep
    apply hr.congr
    filter_upwards [ho.eventually_mem hy,he,hr.eventually] with z hz hze hzr
    have eq : holGerm z F = b z hz := (H z hz).unique (by
      filter_upwards [((punct_nhds D z).comp (punctOn_val D z U)).eventually (rep_holGerm hzr),
        hze] with p hp hpf using hp.trans hpf) (h z hz)
    simp only [g,dite_eq_left hz,← eq]
    exact (rep_holGerm hzr).self_of_nhds.symm
  · intro p hp
    simp only [g,dite_eq_left hp]
    have he := h p.val hp
    rw [punctOn,punct,comap_comap,away,eventually_comap,eventually_nhdsWithin_iff] at he
    exact he.self_of_nhds p.property ⟨p,hp⟩ rfl

/-- Identities established on the punctured overlap determine the full overlap. -/
theorem equality (hD : SNC Y.π D) (ho : IsOpen U) {f g : Y.ratPt → ℂ}
    (hf : ∀ y ∈ U, ContinuousAt f y) (hg : ∀ y ∈ U, ContinuousAt g y)
    (he : ∀ p : Off D, p.val ∈ U → f p.val = g p.val) : Set.EqOn f g U := by
  have e : (fun p : U => f p.val) = fun p : U => g p.val :=
    (dense_incl hD.isClosed hD.isCartier ho).equalizer
      (continuous_iff_continuousAt.mpr fun p => (hf p.val p.property).comp continuousAt_subtype_val)
      (continuous_iff_continuousAt.mpr fun p => (hg p.val p.property).comp continuousAt_subtype_val)
      (funext fun p => he p.val p.property)
  exact fun y hy => congrFun e ⟨y,hy⟩

/-- From punctured scalar transitions to a global holomorphic cocycle. -/
theorem lift (hD : SNC Y.π D) (V : I → Set Y.ratPt) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, ∃ i, x ∈ V i) (d : I → I → Off D → ℂ)
    (hol : ∀ i j p, p.val ∈ V i → p.val ∈ V j → HolAt (d i j) p)
    (inv : ∀ i j p, p.val ∈ V i → p.val ∈ V j → d i j p * d j i p = 1)
    (comp : ∀ i j k p, p.val ∈ V i → p.val ∈ V j → p.val ∈ V k →
      d i j p * d j k p = d i k p)
    (hb : ∀ i j, BelowPole D (V i ∩ V j) (d i j)) :
    ∃ C : HolCocycle Y.ratPt I, C.domain = V ∧
      ∀ i j (p : Off D), p.val ∈ V i → p.val ∈ V j → C.factor i j p.val = d i j p := by
  choose g hg he using fun i j => extend hD ((ho i).inter (ho j)) (f := d i j)
    (fun p hp => hol i j p hp.1 hp.2) (hb i j)
  refine ⟨⟨V,ho,hc,g,fun i j y hi hj => hg i j y ⟨hi,hj⟩,?_,?_⟩,rfl,
    fun i j p hi hj => he i j p ⟨hi,hj⟩⟩
  · intro i j y hi hj
    have e : Set.EqOn (fun x => g i j x * g j i x) (fun _ => (1 : ℂ)) (V i ∩ V j) := by
      apply equality hD ((ho i).inter (ho j))
      · exact fun z hz => (hg i j z hz).continuousAt.mul (hg j i z ⟨hz.2,hz.1⟩).continuousAt
      · exact fun _ _ => continuousAt_const
      · intro p hp
        rw [he i j p hp, he j i p ⟨hp.2,hp.1⟩, inv i j p hp.1 hp.2]
    exact left_ne_zero_of_mul_eq_one (e (show y ∈ V i ∩ V j from ⟨hi,hj⟩))
  · intro i j k y hi hj hk
    have e : Set.EqOn (fun x => g i j x * g j k x) (g i k) (V i ∩ V j ∩ V k) := by
      apply equality hD (((ho i).inter (ho j)).inter (ho k))
      · exact fun z hz => (hg i j z hz.1).continuousAt.mul (hg j k z ⟨hz.1.2,hz.2⟩).continuousAt
      · exact fun z hz => (hg i k z ⟨hz.1.1,hz.2⟩).continuousAt
      · intro p hp
        rw [he i j p hp.1, he j k p ⟨hp.1.2,hp.2⟩, he i k p ⟨hp.1.1,hp.2⟩,
          comp i j k p hp.1.1 hp.1.2 hp.2]
    exact e (show y ∈ V i ∩ V j ∩ V k from ⟨⟨hi,hj⟩,hk⟩)


section Algebraic
variable [Smooth Y.π] [IsProjective Y.π]

/-- The analytification of the algebraic representative has frames with the
prescribed transition *germs*. The discontinuous change of gauge cancels. -/
theorem realize (C : HolCocycle Y.ratPt I) :
    ∃ (M : Y.X.Line) (u : I → (HolSheaf Y.ratPt).Rawˣ),
      (Y.holLine cxPt M).Isomorphic C.line ∧
      (∀ i x, x ∈ C.domain i → (Y.holLine cxPt M).RegAt x (u i)) ∧
      ∀ i j x, x ∈ C.domain i → x ∈ C.domain j →
        holGerm x (C.factor i j) = (↑((u j)⁻¹) * (u i).val : (HolSheaf Y.ratPt).Raw) x := by
  obtain ⟨M,e⟩ := AnalyticLine.algebraize Y C.line
  obtain ⟨v,hv⟩ := e.symm
  refine ⟨M,fun i => v * C.frame i,e,?_,?_⟩
  · intro i x hi
    rw [← hv, Units.val_mul]
    exact LineBundle.regAt_principal_mul.mpr (C.regular hi)
  · intro i j x hi hj
    have h : (v * C.frame j)⁻¹ * (v * C.frame i) = (C.frame j)⁻¹ * C.frame i := by
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    rw [C.germ_ratio hi hj, ← Units.val_mul, ← Units.val_mul, h]

/-- No prescribed algebraization, no cocycle at the removed points, no
metric or positivity input. The punctured changes are retained on every
ordered overlap, not just pointwise up to absolute value. -/
theorem algebraize (hD : SNC Y.π D) (V : I → Set Y.ratPt) (ho : ∀ i, IsOpen (V i))
    (hc : ∀ x, ∃ i, x ∈ V i) (d : I → I → Off D → ℂ)
    (hol : ∀ i j p, p.val ∈ V i → p.val ∈ V j → HolAt (d i j) p)
    (inv : ∀ i j p, p.val ∈ V i → p.val ∈ V j → d i j p * d j i p = 1)
    (comp : ∀ i j k p, p.val ∈ V i → p.val ∈ V j → p.val ∈ V k →
      d i j p * d j k p = d i k p)
    (hb : ∀ i j, BelowPole D (V i ∩ V j) (d i j)) :
    ∃ (M : Y.X.Line) (u : I → (HolSheaf Y.ratPt).Rawˣ) (g : I → I → Y.ratPt → ℂ),
      (∀ i x, x ∈ V i → (Y.holLine cxPt M).RegAt x (u i)) ∧
      (∀ i j x, x ∈ V i → x ∈ V j → HolAt (g i j) x ∧ g i j x ≠ 0 ∧
        holGerm x (g i j) = (↑((u j)⁻¹) * (u i).val : (HolSheaf Y.ratPt).Raw) x) ∧
      ∀ i j (p : Off D), p.val ∈ V i → p.val ∈ V j → g i j p.val = d i j p := by
  obtain ⟨C,rfl,he⟩ := lift hD V ho hc d hol inv comp hb
  obtain ⟨M,u,_,hr,hg⟩ := realize C
  exact ⟨M,u,C.factor,hr,fun i j x hi hj =>
    ⟨C.hol i j x hi hj, C.ne i j x hi hj, hg i j x hi hj⟩,he⟩

#print axioms realize
#print axioms algebraize
end Algebraic

#print axioms extend
#print axioms equality
#print axioms lift
end ExtendCocycle
end Positive.Active.Deng
end
