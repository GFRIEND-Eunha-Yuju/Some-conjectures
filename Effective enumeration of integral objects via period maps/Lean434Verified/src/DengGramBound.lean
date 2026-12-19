import DengGramTransition

/-! # Plücker bounds for a possibly non-locally-free terminal image

Extend the top wedge into the exterior power of the *ambient* bundle using
its double dual.  Bound the resulting regular Plücker section without ever
choosing a basis of the image near the boundary.  In particular no inverse
minor or bound on a change of generators occurs in the estimate.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open scoped ComplexConjugate
namespace Positive.Active.Deng.SatSingular.GramBound
open Higgs.Plucker KernelSym TorsionDet GramTransition SatPositive Kahler
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 95000
set_option backward.isDefEq.respectTransparency false

section Extension
variable {X : Scheme.{0}} [IsIntegral X] {E N : ModSh.{0,0,0} X.𝒪} {r : ℕ}
    (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hr : genericRank E = r)

/-- A map into a vector bundle kills the full generization kernel. -/
theorem torsion_le (hN : N.VB) (f : E.Hom N) : torsion E ≤ f.ker := by
  refine ModSh.Sub.le_def.mpr fun x v hv ↦ ?_
  change (genericGen x).actMod E v = 0 at hv
  change f x v = 0
  obtain ⟨s,hs,rfl⟩ := E.exists_regAt v
  apply (hN x).generic_injective
  rw [(genericGen x).actMod_regAt hs] at hv
  rw [map_zero]
  refine ((genericGen x).actMod_regAt (f.regAt hs)).trans ?_
  exact (congrArg (f (genericPoint X)) hv).trans (map_zero _)

omit [IsIntegral X] in
private def bidual (hN : N.VB) (hd : (hN.fp.ihom X.𝒪.self).FP) :
    N.Equiv (hull hN.fp hd) := by
  refine ModSh.Equiv.ofBijective (intoHull _ _) fun x ↦ ?_
  let := (hN x).free
  let := (hN x).finite
  exact (Module.evalEquiv (X.𝒪 x) (N x)).bijective

/-- The vector-bundle version of determinant extension. Only the target is
required to be locally free. -/
def extendVB (hN : N.VB) (f : (E.exterior r).Hom N) :
    (detLine π hE hr).toMod.Hom N := by
  let := LocallyOfFiniteType.isLocallyNoetherian π
  let a := wedgeImage_fp π hE hr
  let b := wedgeDual_fp π hE hr
  let g := (torsion _).liftQ f (torsion_le hN f)
  let hd := dual_fp hN.fp
  let h := hd.precomp b X.𝒪.self (a.precomp hN.fp X.𝒪.self g)
  exact (bidual hN hd).symm.toHom.comp (h.comp (detEquiv π hE hr).toHom)

theorem extendVB_apply (hN : N.VB) (f : (E.exterior r).Hom N) (x : X)
    (v : (E.exterior r) x) :
    extendVB π hE hr hN f x (detMap π hE hr x v) = f x v := by
  let := LocallyOfFiniteType.isLocallyNoetherian π
  let e := bidual hN (dual_fp hN.fp) x
  change e.symm _ = _
  apply e.symm_apply_eq.mpr
  apply LinearMap.ext
  intro l
  let g := (torsion _).liftQ f (torsion_le hN f)
  exact detMap_eval π hE hr x v (l.comp (g x))

/-- The genuine algebraic Plücker map, including at singular stalks. -/
def plucker (hN : N.VB) (j : E.Hom N) : (detLine π hE hr).toMod.Hom (N.exterior r) :=
  extendVB π hE hr (hN.exterior r) (j.exterior r)

theorem plucker_wedge (hN : N.VB) (j : E.Hom N) (x : X) (v : Fin r → E x) :
    plucker π hE hr hN j x (detMap π hE hr x (Wedge.wedge (X.𝒪 x) r v)) =
      Wedge.wedge (X.𝒪 x) r (j x ∘ v) :=
  (extendVB_apply π hE hr (hN.exterior r) (j.exterior r) x _).trans (j.exterior_wedge x v)
end Extension

section Pairing
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}

/-- Exterior Hermitian pairing over ℂ, written without any norm instance on
exterior powers. -/
def pairing (r : ℕ) : Wedge ℂ r H →ₗ⋆[ℂ] Wedge ℂ r H →ₗ[ℂ] ℂ :=
  let d := (exteriorPower.pairingDual ℂ H r).comp (Wedge.equiv ℂ (Dual ℂ H) r).toLinearMap
  let f := (Wedge.equiv ℂ H r).toLinearMap.lcomp ℂ ℂ
  (f.comp d).comp (Wedge.mapₛₗ r (innerₛₗ ℂ))

theorem pairing_wedge (v w : Fin r → H) :
    pairing r (Wedge.wedge ℂ r v) (Wedge.wedge ℂ r w) =
      (Matrix.of fun i j ↦ inner ℂ (v i) (w j)).det := by
  simp only [pairing, LinearMap.comp_apply, Wedge.mapₛₗ_wedge, LinearMap.lcomp_apply,
    LinearEquiv.coe_coe, Wedge.equiv_wedge, exteriorPower.pairingDual_ιMulti_ιMulti]
  exact Matrix.det_transpose _
end Pairing

variable {Z : SchFT ℂ} {D : Set Z.X} {y : Z.ratPt} {r : ℕ}
    {B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    {H : Off D → Type} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
local notation "ℛ" => HolSheaf Z.ratPt

section Estimates
/-- An estimate stable under sums and multiplication by regular scalars
can be checked on wedges of regular germs. This does not require local
freeness or a chosen finite presentation for the analytic sheaf. -/
private theorem wedge_bound (hd : IsClosed D) (a : Equation D y)
    (b : (p : Off D) → (B.exterior r) p.val → ℝ)
    (hz : ∀ p, b p 0 = 0) (hn : ∀ p t, 0 ≤ b p t)
    (ha : ∀ p s t, b p (s + t) ≤ b p s + b p t)
    (hm : ∀ p (c : ℛ p.val) t, b p (c • t) = ‖residue p.val c‖ * b p t)
    (hw : ∀ v : Fin r → B.Raw, (∀ i, B.RegAt y (v i)) →
      Slow (punct D y) (fun p ↦ a.radius p.val)
        (fun p ↦ b p (Wedge.wedge (ℛ p.val) r (fun i ↦ v i p.val))))
    {s : (B.exterior r).Raw} (hs : (B.exterior r).RegAt y s) :
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ b p (s p.val)) := by
  let M := B.exterior r
  let ok (w : M y) := ∃ t : M.Raw, M.RegAt y t ∧ t y = w ∧
    Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ b p (t p.val))
  have all (w : Wedge (ℛ y) r (B y)) : ok w := by
    induction w using Wedge.induction with
    | zero =>
      refine ⟨0, M.regAt_zero y, rfl, fun ε _ ↦ ⟨1,one_pos,?_⟩⟩
      filter_upwards [(punct_val D y).eventually (a.pos hd)] with p hp
      rw [Pi.zero_apply,hz,one_mul]
      exact (Real.rpow_pos_of_pos hp _).le
    | ι v =>
      choose t ht et using fun i ↦ B.exists_regAt (v i)
      exact ⟨_,B.regAt_wedge (v := t) ht,by simp only [et],hw t ht⟩
    | add s t hs ht =>
      obtain ⟨u,hu,eu,su⟩ := hs
      obtain ⟨v,hv,ev,sv⟩ := ht
      exact ⟨u + v,hu.add hv,by rw [Pi.add_apply,eu,ev],
        (su.add sv).mono (.of_forall fun p ↦ ha p _ _)⟩
    | smul c t ht =>
      obtain ⟨u,hu,eu,su⟩ := ht
      obtain ⟨f,hf,ef⟩ := (ℛ).exists_regAt c
      refine ⟨f • u,hf.smul hu,by rw [Pi.smul_apply',ef,eu],?_⟩
      simp only [Pi.smul_apply',hm]
      have hc := (HolSheaf.regAt_values hf).1.continuousAt.tendsto.norm.comp (punct_nhds D y)
      exact su.bounded_mul (B := ‖vals f y‖ + 1) (by positivity)
        ((hc.eventually_lt_const (lt_add_one _)).mono fun _ h ↦ h.le)
        (.of_forall fun p ↦ hn p _)
  obtain ⟨t,ht,et,st⟩ := all (s y)
  apply st.mono
  filter_upwards [(punct_nhds D y).eventually (ht.eventuallyEq hs et)] with p hp
  rw [hp]

/-- Determinants of mixed Gram matrices of regular columns, including
columns which may be dependent, and with a varying ambient metric. -/
theorem mixed_det_slow (hd : IsClosed D) (a : Equation D y)
    (v w : Fin r → (p : Off D) → H p)
    (hv : ∀ i, Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖v i p‖))
    (hw : ∀ i, Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖w i p‖)) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ ‖(Matrix.of fun i j ↦ inner ℂ (v i p) (w j p)).det‖) := by
  classical
  let G := fun z : Z.ratPt ↦ if h : z.val.support ∉ D then
      Matrix.of fun i j ↦ inner ℂ (v i ⟨z,h⟩) (w j ⟨z,h⟩) else 0
  have e (p : Off D) : G p.val = Matrix.of fun i j ↦ inner ℂ (v i p) (w j p) := by
    simp only [G,dite_eq_left p.property]
  have hm : Set.range (fun p : Off D ↦ p.val) ∈ away D y := by
    filter_upwards [show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz
    exact ⟨⟨z,hz⟩,rfl⟩
  have h (i j) : Slow (away D y) a.radius (fun z ↦ ‖G z i j‖) := by
    apply (Slow.comap_iff_of_mem hm _ _).mpr
    apply ((hv i).mul (hw j) ((punct_val D y).eventually (a.pos hd))
      (.of_forall fun _ ↦ norm_nonneg _) (.of_forall fun _ ↦ norm_nonneg _)).mono
    filter_upwards with p
    rw [Function.comp_apply, e, Matrix.of_apply]
    exact norm_inner_le_norm _ _
  apply ((Slow.comap_iff_of_mem hm _ _).mp (slow_det hd a G h)).mono
  filter_upwards with p
  rw [Function.comp_apply,e]

variable (J : Readout B H)

def exteriorRead (r : ℕ) (p : Off D) : (B.exterior r) p.val →ₛₗ[residue p.val] Wedge ℂ r (H p) :=
  Wedge.mapₛₗ r (J p)

/-- The bound for mixed pairing extends from decomposable columns to *all*
regular exterior sections. In particular the Plücker section need not be
locally a wedge at the centre. -/
theorem exterior_slow (hd : IsClosed D) (a : Equation D y)
    (hb : ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖))
    {s t : (B.exterior r).Raw} (hs : (B.exterior r).RegAt y s) (ht : (B.exterior r).RegAt y t) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ ‖pairing r (exteriorRead J r p (s p.val)) (exteriorRead J r p (t p.val))‖) := by
  refine wedge_bound hd a
    (fun p x ↦ ‖pairing r (exteriorRead J r p x) (exteriorRead J r p (t p.val))‖)
    (by simp) (fun _ _ ↦ norm_nonneg _) ?_ ?_ ?_ hs
  · intro p x x'
    rw [map_add, map_add, LinearMap.add_apply]
    exact norm_add_le _ _
  · intro p c x
    rw [map_smulₛₗ, map_smulₛₗ, LinearMap.smul_apply, norm_smul, starRingEnd_apply, norm_star]
  intro v hv
  let u (p : Off D) := exteriorRead J r p (Wedge.wedge (ℛ p.val) r (fun i ↦ v i p.val))
  refine wedge_bound hd a (fun p x ↦ ‖pairing r (u p) (exteriorRead J r p x)‖)
    (by simp) (fun _ _ ↦ norm_nonneg _) ?_ ?_ ?_ ht
  · intro p x x'
    rw [map_add, map_add]
    exact norm_add_le _ _
  · intro p c x
    rw [map_smulₛₗ, map_smul, norm_smul]
  intro w hw
  simp only [u, exteriorRead, Wedge.mapₛₗ_wedge, pairing_wedge, Function.comp_apply]
  exact mixed_det_slow hd a (fun i p ↦ J p (v i p.val)) (fun i p ↦ J p (w i p.val))
    (fun i ↦ hb _ (hv i)) (fun i ↦ hb _ (hw i))
end Estimates

section Density
variable {N : ModSh.{0,0,0} Z.X.𝒪} {L : Z.X.Line}
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    (g : L.toMod.Hom (N.exterior r))

/-- Read the image of a local generator in the punctured exterior metric. -/
def vector (p : Off D) (c : Z.X.𝒪 p.val.val.support) : Wedge ℂ r (H p) :=
  exteriorRead J r p (u.exterior r p.val (g p.val.val.support c))

def density (p : Off D) (c : Z.X.𝒪 p.val.val.support) : ℝ :=
  ‖pairing r (vector u J g p c) (vector u J g p c)‖

theorem density_scale (p : Off D) (c : Z.X.𝒪 p.val.val.support) :
    density u J g p c = ‖p.val.val.evalOs c‖ ^ 2 * density u J g p 1 := by
  have h : vector u J g p c = p.val.val.evalOs c • vector u J g p 1 := by
    have e : g p.val.val.support c = c • g p.val.val.support
        (1 : Z.X.𝒪 p.val.val.support) := by
      rw [← map_smul]
      exact congrArg (g p.val.val.support) (mul_one c).symm
    unfold vector
    rw [e, map_smulₛₗ, map_smulₛₗ]
    exact congrArg (fun d : ℂ ↦ d • vector u J g p 1) (Z.π.value_anHolMap p.val c)
  unfold density
  rw [h, map_smulₛₗ (pairing r), LinearMap.smul_apply, map_smul, norm_smul, norm_smul,
    starRingEnd_apply, norm_star, pow_two, mul_assoc]

open scoped Classical in
/-- Only the restriction off the boundary matters. -/
def weight (y : Z.ratPt) : ℝ :=
  if h : y.val.support ∉ D then Real.log (density u J g ⟨y,h⟩ 1) else 0

theorem weight_off (p : Off D) : weight u J g p.val = Real.log (density u J g p 1) := by
  rw [weight, dite_eq_left p.property]

private theorem image_regular {s : Z.X.𝒪.Raw} (hs : L.RegAt y.val.support s) :
    (B.exterior r).RegAt y (fun z ↦ u.exterior r z (g z.val.support (s z.val.support))) := by
  have ht : (N.exterior r).RegAt y.val.support (g.rawMap s) :=
    g.regAt (LineBundle.toMod_regAt.mpr hs)
  exact (u.exterior r).regAt (x := y) (s := g.rawMap s) ht

/-- This is the local estimate on a regular generator of the algebraic
line; it is valid even when its Plücker image vanishes. -/
theorem density_slow (hd : IsClosed D) (a : Equation D y)
    (hb : ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖))
    {s : Z.X.𝒪.Raw} (hs : L.RegAt y.val.support s) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ density u J g p (s p.val.val.support)) := by
  have ht' := image_regular (y := y) u g hs
  apply (exterior_slow (r := r) J hd a hb ht' ht').mono
  filter_upwards with p
  exact le_refl _

/-- The dual of a regular algebraic frame gives the analytic frame in
which relative exponential growth is measured. -/
theorem inverse_frame {s : Z.X.𝒪.Rawˣ} (hs : L.RegAt y.val.support s.val) :
    (frames (Z.holLine cxPt L⁻¹)).frame (fun z ↦ (z.val.eval s.val)⁻¹) y := by
  let m := (Z.π.anHolMap cxPt).rawMap
  let v := Units.map m.toMonoidHom s
  refine ⟨v⁻¹, (Z.π.anHolMap cxPt).regAt_lineMap hs.inv, ?_⟩
  funext z
  rw [vals_inv, Pi.inv_apply]
  exact congrArg Inv.inv (vals_hol Z cxPt s.val z)

/-- No diagonal estimate: transfer the regular exterior section directly
to the relative weight on the inverse algebraic line. -/
theorem slowAtEdge (hd : IsClosed D) (hc : (boundaryIdeal D).IsCartier)
    (hb : ∀ y : Z.ratPt, y.val.support ∈ D → ∀ a : Equation D y,
      ∀ v : B.Raw, B.RegAt y v →
      Slow (punct D y) (fun p ↦ a.radius p.val) (fun p ↦ ‖J p (v p.val)‖))
    (hp : ∀ p : Off D, 0 < density u J g p 1) : SlowAtEdge D L⁻¹ (weight u J g) := by
  intro y hy
  obtain ⟨a⟩ := equation_exists hc y
  obtain ⟨s,hs⟩ := L.exists_frame' y.val.support
  refine ⟨_,a,inverse_frame (y := y) hs,?_⟩
  have hm : Set.range (fun p : Off D ↦ p.val) ∈ away D y := by
    filter_upwards [show ∀ᶠ z in away D y, z.val.support ∉ D from self_mem_nhdsWithin] with z hz
    exact ⟨⟨z,hz⟩,rfl⟩
  apply (Slow.comap_iff_of_mem hm _ _).mpr
  apply (density_slow u J g hd a (hb y hy a) hs).mono
  filter_upwards with p
  have hn := (s.isUnit.map p.val.val.eval).ne_zero
  have he := pow_pos (norm_pos_iff.mpr (inv_ne_zero hn)) 2
  rw [Function.comp_apply,weight_off,Real.exp_sub,Real.exp_log (hp p),lns,Real.exp_log he,
    density_scale u J g p (s.val p.val.val.support), norm_inv, inv_pow, div_inv_eq_mul,
    mul_comm]
  exact le_refl _
end Density

section Interior
variable {N : ModSh.{0,0,0} Z.X.𝒪} {L : Z.X.Line}
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)
    (g : L.toMod.Hom (N.exterior r))
    {G : Z.ratPt → Matrix (Fin r) (Fin r) ℂ}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {X : Scheme.{0}} {A T : ModSh.{0,0,0} X.𝒪}
    {θ : A.Hom T} {S : A.Sub} {x : X.pt ℂ}

private theorem positive_det (hc : ColumnAt M θ S r x G y) : 0 < ‖(G y).det‖ := by
  obtain ⟨n,q,F,p,v,read,_,_,_,hne,_,_,he⟩ := hc
  rw [he.self_of_nhds]
  exact norm_pos_iff.mpr hne

/-- A nondegenerate Gram matrix forces the generating wedge to be a frame
and gives positivity of the intrinsic density, both at the given point. -/
theorem frame_of_columns (p : Off D) (s : Z.X.Raw)
    (he : density u J g p (s p.val.val.support) = ‖(G p.val).det‖)
    (hc : ColumnAt M θ S r x G p.val) :
    IsUnit (s p.val.val.support) ∧ 0 < density u J g p 1 := by
  have hp := positive_det hc
  rw [← he, density_scale] at hp
  have hn := (left_ne_zero_of_mul hp.ne')
  have ha : p.val.val.eval s ≠ 0 := by
    intro h
    apply hn
    change ‖p.val.val.eval s‖ ^ 2 = 0
    rw [h,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨(p.val.val.eval_ne_zero_iff s).mp ha,
    pos_of_mul_pos_right hp (sq_nonneg _)⟩

/-- A local generating wedge suffices: there is no choice of a global
basis, transition determinant or background metric. -/
theorem gramAt_of_section (hd : IsClosed D) (hp : ∀ t : Off D, 0 < density u J g t 1)
    (p : Off D) {s : Z.X.Raw}
    (hs : L.RegAt p.val.val.support s)
    (he : ∀ t : Off D, density u J g t (s t.val.val.support) = ‖(G t.val).det‖)
    (hc : ColumnAt M θ S r x G p.val) :
    GramAt M θ S r x (frames (Z.holLine cxPt L⁻¹)) (weight u J g) p.val := by
  obtain ⟨hu,_⟩ := frame_of_columns u J g p s (he p) hc
  let t := LineBundle.unitize s
  have ht : L.RegAt p.val.val.support t.val := hs.unitize hu
  refine ⟨G,_,1,hc,inverse_frame (y := p.val) ht,one_pos,?_⟩
  have eq : ∀ᶠ z in 𝓝 p.val.val.support, t.val z = s z :=
    (LineBundle.toMod_regAt.mpr ht).eventuallyEq (LineBundle.toMod_regAt.mpr hs)
      (LineBundle.unitize_apply hu)
  have ho : IsOpen {z : Z.ratPt | z.val.support ∉ D} :=
    hd.isOpen_compl.preimage (Scheme.pt.continuous_support.comp continuous_subtype_val)
  have hsup : Continuous (fun z : Z.ratPt ↦ z.val.support) :=
    Scheme.pt.continuous_support.comp continuous_subtype_val
  filter_upwards [ho.mem_nhds p.property, hsup.continuousAt.tendsto.eventually eq] with z hz hz'
  let w : Off D := ⟨z,hz⟩
  have h : density u J g w (t.val z.val.support) = ‖(G z).det‖ := by
    change t.val z.val.support = s z.val.support at hz'
    rw [hz']
    exact he w
  have hn := (t.isUnit.map z.val.eval).ne_zero
  have e : weight u J g z = Real.log (density u J g w 1) := weight_off u J g w
  rw [e,one_mul,← h,density_scale u J g w (t.val z.val.support),lns,norm_inv,inv_pow,
    Real.log_inv,sub_neg_eq_add]
  change Real.log _ + Real.log (‖z.val.eval t.val‖ ^ 2) =
    Real.log (‖z.val.eval t.val‖ ^ 2 * density u J g w 1)
  have hn' := (pow_pos (norm_pos_iff.mpr hn) 2).ne'
  rw [Real.log_mul hn' (hp w).ne',add_comm]
end Interior

section Generators
variable {E N : ModSh.{0,0,0} Z.X.𝒪} (j : E.Hom N)
    (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

/-- Evaluate the actual images of stalk elements, not an auxiliary set of columns. -/
def columns (p : Off D) (v : Fin r → E p.val.val.support) : Fin r → H p :=
  fun i ↦ J p (u p.val (j p.val.val.support (v i)))

open scoped Classical in
/-- Gram matrix computed on a tuple of sections, extended arbitrarily on the divisor. -/
def matrix (v : Fin r → E.Raw) (z : Z.ratPt) : Matrix (Fin r) (Fin r) ℂ :=
  if h : z.val.support ∉ D then Matrix.gram ℂ
    (columns j u J ⟨z,h⟩ (fun i ↦ v i z.val.support)) else 0

variable [IsIntegral Z.X] [Smooth Z.π] (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)

/-- Equality for *every* tuple of stalk elements, not just a local frame. -/
theorem density_wedge (p : Off D) (v : Fin r → E p.val.val.support) :
    density u J (plucker Z.π hE hr hN j) p (detMap Z.π hE hr p.val.val.support
      (Wedge.wedge (Z.X.𝒪 p.val.val.support) r v)) =
      ‖(Matrix.gram ℂ (columns j u J p v)).det‖ := by
  have e : vector u J (plucker Z.π hE hr hN j) p (detMap Z.π hE hr p.val.val.support
      (Wedge.wedge (Z.X.𝒪 p.val.val.support) r v)) = Wedge.wedge ℂ r (columns j u J p v) := by
    unfold vector
    rw [plucker_wedge]
    exact (congrArg (exteriorRead J r p)
      (u.exterior_wedge p.val (j p.val.val.support ∘ v))).trans
        (Wedge.mapₛₗ_wedge (J p) (u p.val ∘ j p.val.val.support ∘ v))
  unfold density
  rw [e,pairing_wedge]
  rfl

/-- The actual determinant section of a tuple of image generators. -/
def volume (v : Fin r → E.Raw) : Z.X.Raw := fun x ↦
  detMap Z.π hE hr x (Wedge.wedge (Z.X.𝒪 x) r (fun i ↦ v i x))

theorem volume_reg {v : Fin r → E.Raw} {x : Z.X} (hv : ∀ i, E.RegAt x (v i)) :
    (detLine Z.π hE hr).RegAt x (volume hE hr v) :=
  (detMap Z.π hE hr).regAt (E.regAt_wedge (v := v) hv)

theorem density_volume (v : Fin r → E.Raw) (p : Off D) :
    density u J (plucker Z.π hE hr hN j) p (volume hE hr v p.val.val.support) =
      ‖(matrix j u J v p.val).det‖ := by
  rw [matrix,dite_eq_left p.property]
  exact density_wedge j u J hE hr hN p _

theorem density_pos_of_independent (p : Off D) {v : Fin r → E p.val.val.support}
    (hv : LinearIndependent ℂ (columns j u J p v)) :
    0 < density u J (plucker Z.π hE hr hN j) p 1 := by
  have hn := norm_pos_iff.mpr (Matrix.det_gram_ne_zero_iff_linearIndependent.mpr hv)
  rw [← density_wedge j u J hE hr hN p v, density_scale] at hn
  exact pos_of_mul_pos_right hn (sq_nonneg _)
end Generators

section Comparison
variable {X : Scheme.{0}} [IsIntegral X] {E F N : ModSh.{0,0,0} X.𝒪}
    (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hF : F.FT)
    (hr : genericRank E = r) (hs : genericRank F = r) (hN : N.VB)

/-- Generic uniqueness with vector bundle target. -/
theorem extendVB_unique (f : (E.exterior r).Hom N)
    (g : (detLine π hE hr).toMod.Hom N) (he : g.comp (detMap π hE hr) = f) :
    g = extendVB π hE hr hN f := by
  let η := genericPoint X
  have hg (c : (detLine π hE hr).toMod η) : g η c = extendVB π hE hr hN f η c := by
    obtain ⟨w,rfl⟩ := (detMap_generic_bijective π hE hr).surjective c
    exact (congrArg (fun a ↦ a.stalk η w) he).trans (extendVB_apply π hE hr hN f η w).symm
  refine ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun c ↦ ?_)
  obtain ⟨s,h,rfl⟩ := (detLine π hE hr).toMod.exists_regAt c
  apply (hN x).generic_injective
  exact ((genericGen x).actMod_regAt (g.regAt h)).trans ((hg (s η)).trans
    ((genericGen x).actMod_regAt ((extendVB π hE hr hN f).regAt h)).symm)

/-- The identity is on every stalk, not just outside a codimension two set. -/
theorem plucker_comp (j : F.Hom N) (i : E.Hom F) :
    (plucker π hF hs hN j).comp (detArrow π hE hF hr hs i) =
      plucker π hE hr hN (j.comp i) := by
  apply extendVB_unique π hE hr (hN.exterior r) ((j.comp i).exterior r)
  rw [ModSh.Hom.comp_assoc, detArrow_comp_detMap, ← ModSh.Hom.comp_assoc,
    ModSh.Hom.exterior_comp]
  have e : (plucker π hF hs hN j).comp (detMap π hF hs) = j.exterior r :=
    ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun v ↦
      extendVB_apply π hF hs (hN.exterior r) (j.exterior r) x v)
  rw [e]
end Comparison

section Transfer
variable [IsIntegral Z.X] [Smooth Z.π] {E F N : ModSh.{0,0,0} Z.X.𝒪}
    (hE : E.FT) (hF : F.FT) (hr : genericRank E = r) (hs : genericRank F = r)
    (hN : N.VB) (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (J : Readout B H)

/-- Exact metric comparison. No division by the determinant of the inclusion:
the formula remains valid where the comparison vanishes. -/
theorem density_comp (j : F.Hom N) (i : E.Hom F) (p : Off D)
    (c : Z.X.𝒪 p.val.val.support) :
    density u J (plucker Z.π hE hr hN (j.comp i)) p c =
      ‖p.val.val.evalOs (detArrow Z.π hE hF hr hs i p.val.val.support c)‖ ^ 2 *
        density u J (plucker Z.π hF hs hN j) p 1 := by
  rw [← plucker_comp Z.π hE hF hr hs hN j i]
  exact density_scale u J (plucker Z.π hF hs hN j) p _

/-- The genuine saturation in the ambient bundle. The metric correction
is the squared modulus of the canonical determinant comparison. -/
theorem density_saturation (j : E.Hom N) (hi : Injective (j (genericPoint Z.X))) (p : Off D) :
    let hf := (saturation_fp Z.π hN.fp j).ft
    let hh := (saturation_rank j hi).trans hr
    let d := detArrow Z.π hE hf hr hh (toSaturation j)
    density u J (plucker Z.π hE hr hN j) p 1 = ‖p.val.val.eval (ModSh.lineCoeff d)‖ ^ 2 *
      density u J (plucker Z.π hf hh hN (TorsionDet.saturation j).subtype) p 1 := by
  exact density_comp hE (saturation_fp Z.π hN.fp j).ft hr ((saturation_rank j hi).trans hr)
    hN u J (TorsionDet.saturation j).subtype (toSaturation j) p 1
end Transfer

section Applications
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 290000
variable [IsIntegral Z.X] [Smooth Z.π] {E N : ModSh.{0,0,0} Z.X.𝒪}
    (j : E.Hom N) (u : ModSh.Map (Z.π.anHolMap cxPt) N B)
    (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
    {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (b : P.Hom R.bundle)
    (q : P.Hom B) (hq : ∀ z, Surjective (q z))
local notation "J₀" => quotientRead R b q hq
local notation "g₀" => plucker Z.π hE hr hN j

/-- Every section of the determinant, including one not in the image of
`detMap` at the centre, has slow squared exterior norm. No rank condition
on the punctured locus is needed for this estimate. -/
theorem subquotient_slow (a : Equation D y) {s : Z.X.Raw}
    (hs : (detLine Z.π hE hr).RegAt y.val.support s) :
    Slow (punct D y) (fun p ↦ a.radius p.val)
      (fun p ↦ density u J₀ g₀ p (s p.val.val.support)) :=
  density_slow u J₀ g₀ R.snc.isClosed a (fun _ hv ↦ quotientRead_slow R b q hq hv a) hs

/-- Enough independent images at each good point suffice. In particular
there is no estimate for the coefficients of these tuples at the edge. -/
theorem subquotient_edge (hi : ∀ p : Off D, ∃ v : Fin r → E p.val.val.support,
    LinearIndependent ℂ (columns j u J₀ p v)) :
    SlowAtEdge D (detLine Z.π hE hr)⁻¹ (weight u J₀ g₀) := by
  apply slowAtEdge u J₀ g₀ R.snc.isClosed R.snc.isCartier
    (fun _ _ a _ hv ↦ quotientRead_slow R b q hq hv a)
  intro p
  obtain ⟨v,hv⟩ := hi p
  exact density_pos_of_independent j u J₀ hE hr hN p hv

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {T : ModSh.{0,0,0} Z.X.𝒪} {θ : N.Hom T} {S : N.Sub}
    {A : Z.X.Line}

include hN in
/-- On the good open it is enough to identify the Gram matrices of actual
regular columns with polarized horizontal germs. On the boundary there is
no hypothesis on the image sheaf beyond finite type and its generic rank. -/
theorem approximable [IsProjective Z.π] (hk : S ≤ θ.ker)
    (hi : ∀ p : Off D, ∃ v : Fin r → E.Raw, (∀ i, E.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ S r p.val.val (matrix j u J₀ v) p.val)
    (hw : FixedCollars D (detLine Z.π hE hr)⁻¹ A) :
    Approximable (detLine Z.π hE hr)⁻¹ := by
  have hp (p : Off D) : 0 < density u J₀ g₀ p 1 := by
    obtain ⟨v,_,hc⟩ := hi p
    exact (frame_of_columns u J₀ g₀ p (volume hE hr v)
      (density_volume j u J₀ hE hr hN v p) hc).2
  have hb := slowAtEdge u J₀ g₀ R.snc.isClosed R.snc.isCartier
    (fun _ _ a _ hv ↦ quotientRead_slow R b q hq hv a) hp
  apply approximable_of_slow (M := M) (r := r) (ρ := fun z : Z.ratPt ↦ z.val)
    hk R.snc.isClosed R.snc.isCartier _ hb hw
  intro z hz
  obtain ⟨v,hv,hc⟩ := hi ⟨z,hz⟩
  exact gramAt_of_section u J₀ g₀ R.snc.isClosed hp ⟨z,hz⟩ (volume_reg hE hr hv)
    (density_volume j u J₀ hE hr hN v) hc
end Applications

#print axioms extendVB_apply
#print axioms extendVB_unique
#print axioms plucker_wedge
#print axioms pairing_wedge
#print axioms mixed_det_slow
#print axioms exterior_slow
#print axioms density_slow
#print axioms slowAtEdge
#print axioms gramAt_of_section
#print axioms density_wedge
#print axioms plucker_comp
#print axioms density_saturation
#print axioms subquotient_slow
#print axioms subquotient_edge
#print axioms approximable
end Positive.Active.Deng.SatSingular.GramBound

/-! ## The actual saturated last image in the marked grading -/
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)

/-- The determinant here is the one from the saturation *in the kernel*.
For its Plücker embedding we use the actual inclusion into the Hodge piece.
The sheaf `K₁.mod` need not be a bundle even along the boundary. -/
theorem sat_of_plucker_columns {B P' : ModSh.{0,0,0} (HolSheaf X.T.B.Z.ratPt)}
    (u : ModSh.Map (X.T.B.Z.π.anHolMap cxPt) N₁ B)
    {k : ℕ} (R' : Higgs.Plucker.GeneralSNC.Descent.System Δ₁ k) (a : P'.Hom R'.bundle)
    (q : P'.Hom B) (hq : ∀ z, Surjective (q z))
    (hi : ∀ p : Off Δ₁, ∃ v : Fin R₁ → (K₁).mod.Raw,
      (∀ i, (K₁).mod.RegAt p.val.val.support (v i)) ∧
      ColumnAt M θ₁ S₁ R₁ p.val.val
        (GramBound.matrix ι₁ u (GramTransition.quotientRead R' a q hq) v) p.val)
    {T : X.T.B.Z.X.Line} (hw : FixedCollars Δ₁ D₁⁻¹ T) : Approximable D₁⁻¹ :=
  GramBound.approximable ι₁ u (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB).ft
    (X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB) (SatKernel.graded_piece_vb_all C₁ hB k₁)
    R' a q hq (X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB) hi hw

#print axioms sat_of_plucker_columns
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
