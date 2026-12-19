import DengLiftedMatrix

/-! # Single-valued logarithmic differential matrices

The differential is pulled back along analytic maps by lifting sections of
individual grades.  Deck transport of the two frames therefore implies deck
invariance of their coefficient matrix.  Only the evaluation of the descended
matrix uses the principal branch; its analytic germs use local branches.
-/
noncomputable section
open Filter Topology Metric Module AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS OAI.NumberTheory.Vojta.Geometry
set_option maxHeartbeats 2700000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 460000
set_option backward.isDefEq.respectTransparency false
namespace Positive.Active.Deng
open PathGeneration HodgeAdapter Q478.Twelve.CentralPolarization
  Q478.Twelve.PolarizedDifferential Q478.Twelve.PolarizedCurvature PolyDisc Higgs.Plucker
  Higgs.Plucker.Unipotent
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {M : Model V} {r t d : ℕ} {F : Cn d → Flag M} {p : ℤ} {ρ s : ℝ}
  {A : Finset (Fin d)} {z : Cn d}

/-- Full chain rule, valid also in directions in the kernel of the coordinate map. -/
theorem lowering_pullback {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {H : E → Flag M} {g : G → E} {x : G}
    (hh : HAt H (g x)) (hg : AnalyticAt ℂ g x) (u : G) :
    lowering (H ∘ g) x u = lowering H (g x) (fderiv ℂ g x u) := by
  have hc : HAt (H ∘ g) x := Horizontal.comp (f := fun z => (H z).fil) (φ := g) hh hg
  have piece (i : ℤ) (v : V) (hv : v ∈ (H (g x)).grade i) :
      lowering (H ∘ g) x u v = lowering H (g x) (fderiv ℂ g x u) v := by
    obtain ⟨a,ha,hav,_⟩ := hh.lift i v hv.1
    have e := lowering_section (F := H ∘ g) hc (ha.comp hg) u
    rw [fderiv_comp _ ha.hol.differentiableAt hg.differentiableAt,
      ContinuousLinearMap.comp_apply,Function.comp_apply,Function.comp_apply,
      ← lowering_section hh ha, hav, Q_on_grade _ _ hv,ite_eq_left rfl] at e
    exact e
  apply LinearMap.ext
  intro v
  rw [← (H (g x)).sum_Q v,map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => piece i _ ((H (g x)).Q_mem i v)

namespace ProjectedFrame
variable (S : ProjectedFrame F A ρ p r) (T : ProjectedFrame F A ρ (p-1) t)

/-- The two bases transform by the same constant marking on each deck generator. -/
def Deck : Prop := ∀ i ∈ A, ∃ e : V ≃ₗ[ℂ] V, (∀ u v, M.h (e u) (e v) = M.h u v) ∧
  ∀ z ∈ logBox A ρ, Carries e (F z) (F (step i z)) ∧
    (∀ v, S.read (step i z) v = e (S.read z v)) ∧
    (∀ v, T.read (step i z) v = e (T.read z v))

theorem logVector_step {i : Fin d} (hi : i ∈ A) (a z : Cn d) (k : Fin d) :
    logVector A a (step i z) k = logVector A a z k := by
  by_cases hk : k = i
  · subst k; simp only [logVector,ite_eq_left hi]
  · simp only [logVector,step_other hk]

theorem raw_step (hf : ∀ z ∈ logBox A ρ, HAt F z) (hd : S.Deck T)
    (a : Cn d) (k : Fin d) {i : Fin d} (hi : i ∈ A) (hz : z ∈ logBox A ρ) :
    S.raw T a k (step i z) = S.raw T a k z := by
  obtain ⟨e,hiso,he⟩ := hd i hi
  have hst : AnalyticAt ℂ (step i) z := analyticAt_id.add analyticAt_const
  have hh := hf _ (step_mem hi hz)
  have hc : HAt (F ∘ step i) z := Horizontal.comp (f := fun z => (F z).fil) (φ := step i) hh hst
  have hn : ∀ᶠ y in 𝓝 z, Carries e (F y) ((F ∘ step i) y) := by
    filter_upwards [(logBox_open A).mem_nhds hz] with y hy using (he y hy).1
  have ht := lowering_marked (F := F) (H := F ∘ step i) (e := e)
    (hf z hz) hc hiso hn (logVector A a z k)
  have hd' : fderiv ℂ (step i) z = ContinuousLinearMap.id ℂ (Cn d) := by
    exact (fderiv_add_const (𝕜 := ℂ) (x := z) (f := id) (Pi.single i turn)).trans fderiv_id
  rw [lowering_pullback hh hst,hd',ContinuousLinearMap.id_apply] at ht
  symm
  apply S.raw_unique T a k (step_mem hi hz)
  intro v
  rw [(he z hz).2.2, S.raw_apply T a k hz, (he z hz).2.1, logVector_step hi, ht,
    LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply]

def downMatrix (a : Cn d) (k : Fin d) (w : Cn d) := S.raw T a k (logBranch A w)

theorem downMatrix_proj (hf : ∀ z ∈ logBox A ρ, HAt F z) (hd : S.Deck T)
    (a : Cn d) (k : Fin d) (hz : z ∈ logBox A ρ) :
    S.downMatrix T a k (logProjection A z) = S.raw T a k z :=
  box_principal (S.raw T a k) (fun _ hi _ hy => S.raw_step T hf hd a k hi hy) hz

theorem downMatrix_analytic (hρ : 0 < ρ) (hf : ∀ z ∈ logBox A ρ, HAt F z) (hd : S.Deck T)
    (a : Cn d) (k : Fin d) (i : Fin r) (hz : z ∈ sncBox A ρ) :
    AnalyticAt ℂ (fun y => S.downMatrix T a k y (Pi.single i 1)) z := by
  have hb (w : Cn d) (hw : w ∈ sncBox A ρ) : boxBranch A z w ∈ logBox A ρ := by
    rw [← preimage_sncBox hρ, Set.mem_preimage, boxBranch_proj hz hw]; exact hw
  refine ((S.raw_analytic T hf (hb z hz) a k i).comp (boxBranch_analytic hz)).congr ?_
  filter_upwards [(sncBox_open A).mem_nhds hz] with w hw
  rw [Function.comp_apply,← S.downMatrix_proj T hf hd a k (hb w hw),boxBranch_proj hz hw]

/-- A punctured chart and its two Hodge metrics suffice. The matrix, its
analyticity, and its uniform estimates are all constructed here. -/
theorem downMatrix_near {Y : SchFT ℂ} {D : Set Y.X} {U : Set Y.ratPt} {y : Y.ratPt}
    {W W' : OffOn D U → Type*}
    [∀ q, SeminormedAddCommGroup (W q)] [∀ q, NormedSpace ℂ (W q)]
    [∀ q, SeminormedAddCommGroup (W' q)] [∀ q, NormedSpace ℂ (W' q)]
    {m : (q : OffOn D U) → Cn r →ₗ[ℂ] W q} {n : (q : OffOn D U) → Cn t →ₗ[ℂ] W' q}
    {c : OffOn D U → Cn d} (hD : IsClosed D) (hs : 0 < s) (hsρ : s < ρ)
    (hf : ∀ z ∈ logBox A ρ, HAt F z) (hd : S.Deck T) (a : Cn d)
    (hc : ∀ᶠ q in punctOn D y U, c q ∈ sncSubbox A s ∧ HolAt c q)
    (hm : ∀ᶠ q in punctOn D y U, ∀ v, ‖m q v‖ =
      hodgeNorm (F (logBranch A (c q))) (S.read (logBranch A (c q)) v))
    (hn : ∀ᶠ q in punctOn D y U, ∀ v, ‖n q v‖ =
      hodgeNorm (F (logBranch A (c q))) (T.read (logBranch A (c q)) v)) :
    ∀ k, HiggsNear m n y (S.downMatrix T a k ∘ c) := by
  refine HiggsNear.of_logLowering (t := c) (a := a) (b := p)
    (u := fun q v => S.read (logBranch A (c q)) v) (v := fun q v => T.read (logBranch A (c q)) v)
    (L := fun k => S.downMatrix T a k ∘ c) hD hs hsρ hf (hc.mono fun _ h => h.1) ?_ ?_ hn ?_
  · filter_upwards [hc] with q hq k i j
    have ht : c q ∈ sncBox A ρ := fun l => ⟨lt_of_le_of_lt (hq.1 l).1 hsρ, (hq.1 l).2⟩
    have h := S.downMatrix_analytic T (hs.trans hsρ) hf hd a k i ht
    exact (holAt_of_analyticAt (((ContinuousLinearMap.proj j : Cn t →L[ℂ] ℂ).analyticAt _).comp h)).comp hq.2
  · filter_upwards [hm] with q hq v using ⟨S.read_mem _ _,hq v⟩
  · filter_upwards [hc] with q hq k v
    exact S.raw_apply T a k (logSubbox_subset hs hsρ (logWindow_subbox (logBranch_window hq.1))) v

#print axioms lowering_pullback
#print axioms raw_step
#print axioms downMatrix_proj
#print axioms downMatrix_analytic
#print axioms downMatrix_near
end ProjectedFrame
end Positive.Active.Deng
end
