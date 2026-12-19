import TestPower60RamifyRootWedge
import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
import OAI.NumberTheory.Transcendence.Geo.Proj.Twist
import OAI.NumberTheory.Transcendence.Geo.Ideal.Line
import OAI.NumberTheory.Transcendence.Geo.Ideal.Decompose

/-! The Jacobian of the Fermat square as a global arrow of sheaves.  The
correction is the *specified* section of a power of the common root line.
No purity hypothesis is needed: below the top dimension both sides vanish. -/
noncomputable section
namespace Q478.Power60.Ramify
open AlgebraicGeometry CategoryTheory Limits Scheme Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence Function
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6500

variable {X Y : Scheme.{0}} {α : Type} {ι : Type*} {m d : ℕ} {p : Y ⟶ X} {f : X ⟶ base}
    {a : X ⟶ PSpace α} {q : Y ⟶ PSpace α} {D : ι → X.IdealSheafData}

private lemma axis {R V W : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (F : V →ₗ[R] W) {v : V} {w : W} {t b : R}
    (hv : Bijective (fun r : R ↦ r • v)) (hw : Bijective (fun r : R ↦ r • w))
    (e : F v = t • w) (ht : t ∈ R⁰) (hb : b ∈ R⁰) (eq : Ideal.span {t} = Ideal.span {b}) :
    Injective F ∧ Injective (fun u : W ↦ b • u) ∧
    ∀ z, (∃ x, F x = z) ↔ ∃ u : W, b • u = z := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y h
    obtain ⟨r,rfl⟩ := hv.surjective x
    obtain ⟨s,rfl⟩ := hv.surjective y
    simp only [map_smul, e, smul_smul] at h
    rw [(mul_cancel_right_mem_nonZeroDivisors ht).mp (hw.injective h)]
  · intro x y h
    obtain ⟨r,rfl⟩ := hw.surjective x
    obtain ⟨s,rfl⟩ := hw.surjective y
    simp only [smul_smul] at h
    rw [(mul_cancel_left_mem_nonZeroDivisors hb).mp (hw.injective h)]
  · intro z
    obtain ⟨r,rfl⟩ := hw.surjective z
    have he : (∃ x, F x = r • w) ↔ r ∈ Ideal.span {t} := by
      rw [Ideal.mem_span_singleton]
      constructor
      · rintro ⟨x,hx⟩
        obtain ⟨c,rfl⟩ := hv.surjective x
        rw [map_smul, e, smul_smul, mul_comm] at hx
        exact ⟨c, (hw.injective hx).symm⟩
      · rintro ⟨c,rfl⟩
        exact ⟨c • v, by rw [map_smul,e,smul_smul,mul_comm]⟩
    rw [he, eq, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c,rfl⟩; exact ⟨c • w, by rw [smul_smul]⟩
    · rintro ⟨x,hx⟩
      obtain ⟨c,rfl⟩ := hw.surjective x
      rw [smul_smul] at hx
      exact ⟨c, (hw.injective hx).symm⟩

/-- Both arrows have the same image inside the twist.  Taking the range
there (rather than in each stalk separately) gives a regular quotient. -/
private lemma factor {V W : ModSh.{0,0,0} Y.𝒪} (F : V.Hom W) {B : Y.Line} {b : Y.Raw}
    (hb : B.Reg b) (h : ∀ y, Injective (F y) ∧ Injective (fun u : W y ↦ b y • u) ∧
      ∀ z : W y, (∃ x, F y x = z) ↔ ∃ u : W y, b y • u = z) :
    ∃ e : (V.twist B).Equiv W, e.toHom.comp (V.smulMap b hb) = F := by
  let G := W.smulMap b hb
  let i := (F.twist B).codRestrict G.range (fun y u ↦ ((h y).2.2 _).mp ⟨u,rfl⟩)
  let j := G.codRestrict G.range (fun _ u ↦ ⟨u,rfl⟩)
  have hi (y) : Bijective (i y) := by
    refine ⟨fun _ _ he ↦ (h y).1 (congrArg Subtype.val he), ?_⟩
    rintro ⟨z,hz⟩
    obtain ⟨u,rfl⟩ := ((h y).2.2 z).mpr hz
    exact ⟨u,rfl⟩
  have hj (y) : Bijective (j y) := by
    refine ⟨fun _ _ he ↦ (h y).2.1 (congrArg Subtype.val he), ?_⟩
    rintro ⟨_,u,rfl⟩; exact ⟨u,rfl⟩
  let r := ModSh.Equiv.ofBijective i hi
  let s := ModSh.Equiv.ofBijective j hj
  let e := r.trans s.symm
  refine ⟨e, ModSh.Hom.ext (funext fun y ↦ LinearMap.ext fun u ↦ ?_)⟩
  change e y (b y • (u : V.twist B y)) = F y u
  exact (map_smul (e y) (b y) u).trans (congrArg Subtype.val ((s y).apply_symm_apply (r y u)))

private lemma forms_zero {x : X} (hs : f.SmoothAt x) (hlt : f.rdim x < d) :
    Subsingleton (forms f d x) := by
  obtain ⟨_,hx⟩ := hs.exists_chart
  exact Wedge.subsingleton_of_basis_lt ((plain f).strictBasis (LogSch.unitsMap_strict f x) hx) hlt

private lemma pull_zero {y : Y} (h : Subsingleton (forms f d (p y))) :
    Subsingleton (pullForms p f d y) := by
  have bc := p.map𝒪.isBC_unitMod (forms f d) y
  have hz (z : pullForms p f d y) : z = 0 := by
    induction z using bc.induction with
    | smul s x => rw [h.elim x 0, bc.map_zero, smul_zero]
    | add _ _ hx hy => rw [hx,hy,add_zero]
  exact ⟨fun x y ↦ (hz x).trans (hz y).symm⟩

variable [Fintype α]

/-- Divide the actual exterior differential by any section cutting out the
ramification ideal. The old (unrooted) labels do not enter this ideal. -/
theorem projective_correction (hm : 0 < m) (sq : IsPullback p q a (Fermat.power α m))
    (h : f.SNC (Sum.elim (hyperplane a) D)) (hd : ∀ x, f.rdim x ≤ d)
    {B : Y.Line} {b : Y.Raw} (hb : B.Reg b)
    (cut : ∀ y, ((∏ i, hyperplane q i) ^ (m-1)).stalk y = Ideal.span {b y}) :
    ∃ e : ((pullForms p f d).twist B).Equiv (forms (p ≫ f) d),
      e.toHom.comp ((pullForms p f d).smulMap b hb) = jacobian p f d := by
  have hq := projective_snc hm sq h
  have hc : (∏ i, hyperplane q i).IsCartier := isCartier_prod fun i _ ↦ hq.isCartier (Sum.inl i)
  refine factor (jacobian p f d) hb fun y ↦ ?_
  have ad := adapted_projective hm sq (f := f) (h.restrict Sum.inl_injective) y
  rcases (hd (p y)).eq_or_lt with eq | lt
  · obtain ⟨v,w,t,hv,hw,e,ht⟩ := ad.determinant hm eq
    have pc := (hc.pow (m-1)).principal y
    rw [← stalk_pow] at ht
    exact axis (jacobian p f d y) hv hw e (pc.of_le_span ht.le) (pc.of_le_span (cut y).le)
      (ht.symm.trans (cut y))
  · have hp := pull_zero (p := p) (forms_zero (h.sncAt (p y)).smoothAt lt)
    have ht := forms_zero (hq.sncAt y).smoothAt (ad.rdim.trans_lt lt)
    exact ⟨injective_of_subsingleton _, injective_of_subsingleton _, fun _ ↦
      iff_of_true ⟨0, Subsingleton.elim _ _⟩ ⟨0, Subsingleton.elim _ _⟩⟩

/-- For any coordinates of the upstairs projection we know the line and
section explicitly, not just the isomorphism class of the ramification line. -/
theorem root_correction {L : X.Line} {s : α → X.Raw} {J : α → X.IdealSheafData}
    (hm : 0 < m) (g : L.Generates s) (h : f.SNC (Sum.elim J D))
    (hJ : ∀ i x, (J i).stalk x = Ideal.span {s i x})
    (sq : IsPullback p q g.hom (Fermat.power α m)) {M : Y.Line} {t : α → Y.Raw}
    (gen : M.Generates t) (coord : PSpace.HasCoords q t) (hd : ∀ x, f.rdim x ≤ d) :
    let B := M ^ (Fintype.card α * (m-1))
    let b := (∏ i, t i) ^ (m-1)
    ∃ (hb : B.Reg b) (e : ((pullForms p f d).twist B).Equiv (forms (p ≫ f) d)),
      (∀ y, ((∏ i, hyperplane q i) ^ (m-1)).stalk y = Ideal.span {b y}) ∧
      e.toHom.comp ((pullForms p f d).smulMap b hb) = jacobian p f d := by
  have he : J = hyperplane g.hom := funext fun i ↦ ext_stalk fun x ↦
    (hJ i x).trans (stalk_coords g.hasCoords i x).symm
  rw [he] at h
  have reg : (M ^ Fintype.card α).Reg (∏ i, t i) := by
    simpa only [Finset.prod_const, Finset.card_univ] using
      (LineBundle.reg_prod (I := Finset.univ) (N := fun _ : α ↦ M) (fun i _ ↦ gen.reg i))
  have hb : (M ^ (Fintype.card α * (m-1))).Reg ((∏ i, t i) ^ (m-1)) := by
    rw [pow_mul]; exact reg.pow _
  have cut (y : Y) : ((∏ i, hyperplane q i) ^ (m-1)).stalk y =
      Ideal.span {((∏ i, t i) ^ (m-1)) y} := by
    rw [stalk_pow,stalk_prod,Pi.pow_apply,Finset.prod_apply,← Ideal.span_singleton_pow,
      ← Ideal.prod_span_singleton]
    simp only [stalk_coords coord]
  obtain ⟨e,eq⟩ := projective_correction hm sq h hd hb cut
  exact ⟨hb,e,cut,eq⟩

#print axioms projective_correction
#print axioms root_correction
end Q478.Power60.Ramify
