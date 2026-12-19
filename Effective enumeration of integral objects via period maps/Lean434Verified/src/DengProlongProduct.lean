import DengProlongSection

/-! # Uniqueness and multiplication of the marked prolongations

The multiplication map can acquire zeros on the boundary. We construct it as
an actual holomorphic section, prove its uniqueness by restriction and descend
it via GAGA. Only the comparison of two adapted frames gives an isomorphism.
-/
noncomputable section
open Filter Topology AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.MetricCocycle
set_option maxHeartbeats 3800000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {Y : SchFT ℂ} {D : Set Y.X} {L K : HolLine (Off D)} {A B T : Y.X.Line}
  {w v : Off D → ℝ} {f g : Off D → ℂ}

theorem Presents.upper (h : Presents D L A f (fun V u => Adapted D V (length w u))) :
    Presents D L A f (fun V u => Upper D V (length w u)) := by
  intro y
  obtain ⟨V,a,u,ho,hy,ha,hu,had⟩ := h y
  exact ⟨V,a,u,ho,hy,ha,hu,fun z hz hd e => (had z hz hd e).1⟩

/-- One-sided bounds produce the comparison morphism in the indicated direction. -/
theorem Presents.compare (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (hu : Presents D L A f (fun V u => Upper D V (length w u)))
    (hv : Presents D L B g (fun V u => Adapted D V (length w u))) :
    ∃! s, (Y.holLine cxPt (B / A)).Reg s ∧ ∀ p : Off D, vals s p.val = f p / g p := by
  apply ProlongSection.extend hD _ (fun p => f p / g p)
  intro y
  obtain ⟨V,a,u,ho,hy,ha,hu',had⟩ := hu y
  obtain ⟨W,b,t,ho',hy',hb,ht',hbd⟩ := hv y
  refine ⟨V ∩ W,b * a⁻¹,vals u.val / vals t.val,ho.inter ho',⟨hy,hy'⟩,?_,?_,
    belowPole_ratio_of_upper hD.isClosed L hw (fun p hp => (hu' p hp).1)
      (fun p hp => (ht' p hp).1) had hbd⟩
  · intro z hz
    rw [div_eq_mul_inv,map_mul,map_inv]
    exact (hb z hz.2).mul (ha z hz.1).inv
  · intro p hp
    refine ⟨holAt_ratio (hu' p hp.1).1 (ht' p hp.2).1,?_⟩
    rw [Pi.div_apply,(hu' p hp.1).2,(ht' p hp.2).2,Units.val_mul,map_mul,vals_inv,
      Pi.mul_apply,Pi.inv_apply]
    have h1 := vals_ne a p.val
    have h2 := vals_ne b p.val
    have h3 := hv.ne p
    field_simp

/-- No raw representative of a metric has to be continuous. -/
theorem Presents.mul_upper (hD : IsClosed D) (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p)
    (h : Presents D L A f (fun V u => Upper D V (length w u)))
    (k : Presents D K B g (fun V u => Upper D V (length v u))) :
    Presents D (L * K) (A * B) (f * g) (fun V u => Upper D V (length (w * v) u)) := by
  intro y
  obtain ⟨V,a,u,ho,hy,ha,hu,hau⟩ := h y
  obtain ⟨W,b,t,ho',hy',hb,ht,hbt⟩ := k y
  refine ⟨V ∩ W,a * b,u * t,ho.inter ho',⟨hy,hy'⟩,?_,?_,?_⟩
  · intro z hz
    rw [map_mul]
    exact (ha z hz.1).mul (hb z hz.2)
  · intro p hp
    refine ⟨(hu p hp.1).1.mul (ht p hp.2).1,?_⟩
    simp only [Units.val_mul,map_mul,Pi.mul_apply,(hu p hp.1).2,(ht p hp.2).2]
    exact mul_mul_mul_comm _ _ _ _
  · intro z hz hd e
    have he : length (w * v) (u * t) = fun p => length w u p * length v t p := by
      funext p
      simp only [length,Units.val_mul,map_mul,Pi.mul_apply,norm_mul]
      exact mul_mul_mul_comm _ _ _ _
    rw [he]
    exact (hau z hz.1 hd e).mul (hbt z hz.2 hd e) ((punct_val _ _).eventually (e.pos hD))
      (.of_forall fun p => mul_nonneg (norm_nonneg _) (hw p).le)
      (.of_forall fun p => mul_nonneg (norm_nonneg _) (hv p).le)

variable [Smooth Y.π] [IsProjective Y.π]

theorem Presents.eff (hD : SNC Y.π D) (hw : ∀ p, 0 < w p) (p : Off D)
    (hu : Presents D L A f (fun V u => Upper D V (length w u)))
    (hv : Presents D L B g (fun V u => Adapted D V (length w u))) : Eff (B / A) := by
  obtain ⟨s,⟨hs,he⟩,_⟩ := Presents.compare hD hw hu hv
  exact ProlongSection.eff (B / A) hs (x := p.val) (by
    rw [he]; exact div_ne_zero (hu.ne p) (hv.ne p))

/-- Changing the local estimates and the algebraization does not change the
algebraic isomorphism class. There is no nonemptiness assumption here. -/
theorem Prolongs.unique (hD : SNC Y.π D) (hw : ∀ p, 0 < w p)
    (h : Prolongs D L w A) (k : Prolongs D L w B) : A.Isomorphic B := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  obtain ⟨s,⟨hs,he⟩,_⟩ := Presents.compare hD hw hf.upper hg
  obtain ⟨t,⟨ht,hq⟩,_⟩ := Presents.compare hD hw hg.upper hf
  have hs' := hs.mul ht
  rw [← map_mul,div_mul_div_cancel,div_self',map_one] at hs'
  have he' : s * t = 1 := by
    apply ProlongSection.ext hD _ hs' (LineBundle.reg_one _)
    intro p
    rw [map_mul,map_one,Pi.mul_apply,Pi.one_apply,he,hq,div_mul_div_cancel₀ (hg.ne p),
      div_self (hf.ne p)]
  let u : (HolSheaf Y.ratPt).Rawˣ := ⟨s,t,he', (mul_comm t s).trans he'⟩
  apply AnalyticLine.algebraization.reflects Y
  rw [map_div] at hs
  exact ⟨u,LineBundle.principal_mul_eq_iff.mpr hs⟩

theorem Prolongs.mul_eff (hD : SNC Y.π D) (hw : ∀ p, 0 < w p) (hv : ∀ p, 0 < v p)
    (p : Off D) (h : Prolongs D L w A) (k : Prolongs D K v B)
    (q : Prolongs D (L * K) (w * v) T) : Eff (T / (A * B)) :=
  Presents.eff hD (fun x => mul_pos (hw x) (hv x)) p
    (Presents.mul_upper hD.isClosed hw hv h.choose_spec.upper k.choose_spec.upper) q.choose_spec

theorem Prolongs.power_eff (hD : SNC Y.π D) (hw : ∀ p, 0 < w p) (p : Off D) {m n : ℕ}
    (h : Prolongs D (L ^ m) (w ^ m) A) (k : Prolongs D (L ^ n) (w ^ n) B)
    (q : Prolongs D (L ^ (m+n)) (w ^ (m+n)) T) : Eff (T / (A * B)) := by
  rw [pow_add,pow_add] at q
  exact Prolongs.mul_eff hD (fun x => pow_pos (hw x) _) (fun x => pow_pos (hw x) _) p h k q

#print axioms Presents.compare
#print axioms Presents.mul_upper
#print axioms Presents.eff
#print axioms Prolongs.unique
#print axioms Prolongs.mul_eff
#print axioms Prolongs.power_eff
end Positive.Active.Deng.MetricCocycle
end
