import DengGramImage

/-! # The actual terminal image on its algebraic good locus

A generic embedding into a vector bundle need not be an embedding on all
residue fibres. Spread an adapted *ambient* basis instead. Independently,
check that taking the metric quotient loses no further directions on a
residue fibre. Only the intersection with the open sheet is used below.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 600000
set_option autoImplicit false

namespace Positive.Active.Deng.SatSingular.GramImage.OpenRank
open GramTransition TorsionDet BlockRead Higgs.Plucker

section Algebraic
variable {X : Scheme.{0}} {E N K : ModSh.{0,0,0} X.𝒪} {r : ℕ}

/-- A single list of regular generators, whose images extend to a basis of
    the ambient stalk. This is an algebraic condition, prior to evaluation. -/
def Adapted (j : E.Hom N) (v : Fin r → E.Raw) (x : X) : Prop :=
  (∀ i, E.RegAt x (v i)) ∧
  Submodule.span (X.𝒪 x) (Set.range fun i ↦ v i x) = ⊤ ∧
  ∃ (κ : Type) (_ : Finite κ) (b : Basis (Fin r ⊕ κ) (X.𝒪 x) (N x)),
    ∀ i, b (.inl i) = j x (v i x)

/-- No local freeness of the source is assumed. Only finite type there
    and finite presentation of the ambient module at the generic point. -/
theorem generic_adapted [IsIntegral X] (j : E.Hom N)
    (hf : E.FTAt (genericPoint X)) (hn : N.FPAt (genericPoint X))
    (hr : genericRank E = r) (hi : Injective (j (genericPoint X))) :
    ∃ v : Fin r → E.Raw, ∀ᶠ x in 𝓝 (genericPoint X), Adapted j v x := by
  classical
  let : Field (X.𝒪 (genericPoint X)) := inferInstanceAs (Field X.Fn)
  let := hf.finite
  let := hn.ftAt.finite
  let a := finBasisOfFinrankEq (X.𝒪 (genericPoint X)) (E (genericPoint X)) hr
  have h := a.linearIndependent.map' (j (genericPoint X)) (LinearMap.ker_eq_bot.mpr hi)
  let b := Basis.sumExtend h
  let κ := ↥(Basis.sumExtendIndex h)
  let := Module.Finite.finite_basis b
  let : Finite κ := Finite.of_injective (Sum.inr : κ → Fin r ⊕ κ) Sum.inr_injective
  choose v hv ev using fun i ↦ E.exists_regAt (a i)
  choose w hw ew using fun i : κ ↦ N.exists_regAt (b (.inr i))
  let t : Fin r ⊕ κ → N.Raw := Sum.elim (fun i ↦ j.rawMap (v i)) w
  have ht : ∀ i, N.RegAt (genericPoint X) (t i) := by
    rintro (i|i)
    · exact j.regAt (hv i)
    · exact hw i
  have et : ∀ i, b i = t i (genericPoint X) := by
    rintro (i|i)
    · change Basis.sumExtend h (.inl i) = j (genericPoint X) (v i (genericPoint X))
      rw [ev]
      simp only [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
      rfl
    · exact (ew i).symm
  have hg := hf.eventually_span hv (by rw [show (fun i ↦ v i (genericPoint X)) = ⇑a from funext ev]; exact a.span_eq)
  refine ⟨v,?_⟩
  filter_upwards [eventually_all.mpr fun i ↦ (hv i).eventually, hg,
    hn.eventually_basis ht b et] with x hx hs hb
  obtain ⟨c,hc⟩ := hb
  exact ⟨hx,hs,κ,inferInstance,c,fun i ↦ hc (.inl i)⟩

/-- The very same columns work after enlarging the source whenever the
    comparison is onto. The ambient embedding and generators are retained. -/
theorem Adapted.push {j : E.Hom N} {v : Fin r → E.Raw} {x : X}
    (h : Adapted j v x) (q : E.Hom K) (m : K.Hom N) (eq : m.comp q = j)
    (hq : Surjective (q x)) : Adapted m (fun i ↦ q.rawMap (v i)) x := by
  obtain ⟨hs,hg,κ,hκ,b,hb⟩ := h
  refine ⟨fun i ↦ q.regAt (hs i),?_,κ,hκ,b,?_⟩
  · have ht := congrArg (Submodule.map (q x)) hg
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top,
      LinearMap.range_eq_top.mpr hq] at ht
    exact ht
  · intro i
    rw [hb, ← eq]
    rfl

/-- Inside the kernel one can choose a common generic chart for the raw
    and saturated images, without assuming that the quotient is a bundle. -/
theorem generic_pair [IsIntegral X] (j : E.Hom K) (m : K.Hom N)
    (hf : E.FTAt (genericPoint X)) (hn : N.FPAt (genericPoint X))
    (hk : (saturation j).mod.FTAt (genericPoint X))
    (hr : genericRank E = r) (hi : Injective ((m.comp j) (genericPoint X))) :
    ∃ v : Fin r → E.Raw, ∀ᶠ x in 𝓝 (genericPoint X),
      Adapted (m.comp j) v x ∧ Surjective (toSaturation j x) ∧
      Adapted (m.comp (saturation j).subtype) (fun i ↦ (toSaturation j).rawMap (v i)) x := by
  obtain ⟨v,hv⟩ := generic_adapted (m.comp j) hf hn hr hi
  refine ⟨v,?_⟩
  filter_upwards [hv, hk.eventually_surjective ((toSaturation j).homRegAt _)
    (toSaturation_generic_surjective j)] with x hx hq
  exact ⟨hx,hq,hx.push (toSaturation j) _ rfl hq⟩
end Algebraic

section Residue
variable {R M N V : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup V] [Module ℂ V]
    {σ : R →+* ℂ} {ι : Type} [Fintype ι]

/-- A readout detects residues if every scalar row vanishes on its kernel
    after taking residue. It need not be injective on germs. -/
def Detects (a : M →ₛₗ[σ] V) : Prop :=
  ∀ t, a t = 0 → ∀ f : M →ₗ[R] R, σ (f t) = 0

theorem detects_of_basis (a : M →ₛₗ[σ] V) (b : Basis ι R M)
    (h : LinearIndependent ℂ (fun i ↦ a (b i))) : Detects a := by
  intro t ht f
  have he : ∀ i, σ (b.repr t i) = 0 := by
    apply Fintype.linearIndependent_iff.mp h
    simp only [← map_smulₛₗ, ← map_sum, b.sum_repr, ht]
  rw [← b.sum_repr t, map_sum, map_sum]
  simp only [map_smul, smul_eq_mul, map_mul, he, zero_mul, Finset.sum_const_zero]

theorem Detects.independent {a : M →ₛₗ[σ] V} (h : Detects a) (hs : Surjective σ)
    (b : Basis ι R M) : LinearIndependent ℂ (fun i ↦ a (b i)) := by
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  choose t ht using fun j ↦ hs (c j)
  have hz : a (∑ j, t j • b j) = 0 := by
    simpa only [map_sum,map_smulₛₗ,ht] using hc
  have eq := h _ hz (b.coord i)
  rwa [Basis.coord_apply, b.repr_sum_self, ht] at eq

/-- Every linear combination of values from a submodule is the value of
    one of its elements. The coefficients lift separately; no splitting. -/
theorem lift_span (a : M →ₛₗ[σ] V) (hs : Surjective σ) (P : Submodule R M)
    (v : V) (hv : v ∈ Submodule.span ℂ (Set.range fun t : P ↦ a t.val)) :
    ∃ t : P, a t.val = v := by
  induction hv using Submodule.span_induction with
  | mem v h => exact h
  | zero => exact ⟨0,map_zero a⟩
  | add _ _ _ _ hu hw =>
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨w,rfl⟩ := hw
    exact ⟨u + w,map_add a u.val w.val⟩
  | smul c _ _ hu =>
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨d,rfl⟩ := hs c
    exact ⟨d • u,map_smulₛₗ a d u.val⟩

/-- Any quotient of a residue-faithful readout by the values of the
    actual relations still detects residues, with no flatness assumption. -/
theorem Detects.quotient {W : Type} [AddCommGroup W] [Module ℂ W]
    {a : M →ₛₗ[σ] V} (h : Detects a) (hs : Surjective σ)
    (q : M →ₗ[R] N) (hq : Surjective q) (w : N →ₛₗ[σ] W)
    (hw : ∀ t, w (q t) = 0 → a t ∈ Submodule.span ℂ
      (Set.range fun z : q.ker ↦ a z.val)) : Detects w := by
  intro v hv f
  obtain ⟨t,rfl⟩ := hq v
  obtain ⟨z,hz⟩ := lift_span a hs q.ker _ (hw t hv)
  have eq := h (t - z.val) (by rw [map_sub,hz,sub_self]) (f.comp q)
  simpa only [LinearMap.comp_apply,map_sub,LinearMap.mem_ker.mp z.property,map_zero,sub_zero] using eq
end Residue

section Metric
variable {Z : SchFT ℂ} {D : Set Z.X} {k : ℕ}
    (R : GeneralSNC.Descent.System D k)
    {P B : ModSh.{0,0,0} (HolSheaf Z.ratPt)}
    (e : P.Hom R.bundle) (q : P.Hom B) (hq : ∀ z, Surjective (q z))

/-- Fibre faithfulness of the inclusion of a whole analytic step. -/
structure FaithfulStep : Prop where
  detects : ∀ p : Off D, Detects ((latticeRead R p).comp (e p.val))

/-- Every complex scalar lifts to a constant holomorphic germ. -/
theorem residue_onto (x : Z.ratPt) : Surjective (residue x) :=
  fun c ↦ ⟨algebraMap ℂ (HolOs x) c, (HolRing.value (A := HolOs x)).commutes c⟩

/-- The quotient by the measured kernel is a true fibre readout provided
    the unprojected step was. In particular this works for the last step. -/
theorem quotient_detects (p : Off D)
    (h : Detects ((latticeRead R p).comp (e p.val))) :
    Detects (quotientRead R e q hq p) := by
  apply h.quotient (residue_onto p.val) (q p.val) (hq p.val)
  intro t ht
  rw [quotientRead_apply] at ht
  exact (Submodule.Quotient.mk_eq_zero (relations R e q p)).mp
    ((map_eq_zero_iff _ (relations R e q p).quotientEquivOrthogonal.injective).mp ht)

/-- The normalized columns of a prolonged step are simultaneously a germ
    basis and independent after measurement, in the centre's own chart. -/
theorem prolonged_detects (p : Off D) (P₀ : Z.ratPt → Submodule ℂ (Cn k))
    (hm : Injective ((R.chart p.val).meter p.val))
    {n : ℕ} {L : Cn k →ₗ[ℂ] Cn n} {v : Fin n → Z.ratPt → Cn k}
    (hv : ∀ i, HolAt (v i) p.val)
    (hn : ∀ᶠ z in punct D p.val, R.Normal P₀ p.val L v z.val) :
    Detects ((latticeRead R p).comp ((R.prolong P₀).subtype p.val)) := by
  obtain ⟨s,_,hs⟩ := R.bases_of_normal P₀ p.val (R.center _) hv hn
  obtain ⟨he,b,hb⟩ := hs.self_of_nhds
  apply detects_of_basis _ b
  have hi := (GradedFrame.independent_of_normal R p.val hv hn).map'
    _ (LinearMap.ker_eq_bot.mpr hm)
  have eq (i : Fin n) : latticeRead R p ((R.prolong P₀).subtype p.val (b i)) =
      (R.chart p.val).meter p.val (v i p.val) := by
    change (R.chart p.val).meter p.val (GradedFrame.chartEval R p.val p.val (b i).val) = _
    rw [hb,he,GradedFrame.chartEval_lift R p.val (hv i)]
  simp only [LinearMap.comp_apply,eq]
  exact hi

/-- Eliminate the normal-coordinate witnesses before specializing to the
    (large) incidence flag. -/
theorem detects_of_normal (p : Off D) (P₀ : Z.ratPt → Submodule ℂ (Cn k))
    (hm : Injective ((R.chart p.val).meter p.val)) {n : ℕ}
    (hn : ∃ (L : Cn k →ₗ[ℂ] Cn n) (v : Fin n → Z.ratPt → Cn k),
      (∀ i, HolAt (v i) p.val) ∧ LinearIndependent ℂ (fun i ↦ v i p.val) ∧
      (∀ i, L (v i p.val) = Pi.basisFun ℂ _ i) ∧
      ∀ᶠ z in punct D p.val, R.Normal P₀ p.val L v z.val) :
    Detects ((latticeRead R p).comp ((R.prolong P₀).subtype p.val)) := by
  obtain ⟨_,_,hv,_,_,hn⟩ := hn
  exact prolonged_detects R p P₀ hm hv hn

theorem faithful_prolong (P₀ : Z.ratPt → Submodule ℂ (Cn k))
    (hm : ∀ p : Off D, Injective ((R.chart p.val).meter p.val))
    (n : Z.ratPt → ℕ)
    (hn : ∀ x, ∃ (L : Cn k →ₗ[ℂ] Cn (n x)) (v : Fin (n x) → Z.ratPt → Cn k),
      (∀ i, HolAt (v i) x) ∧ LinearIndependent ℂ (fun i ↦ v i x) ∧
      (∀ i, L (v i x) = Pi.basisFun ℂ _ i) ∧
      ∀ᶠ z in punct D x, R.Normal P₀ x L v z.val) :
    FaithfulStep R (R.prolong P₀).subtype :=
  ⟨fun p ↦ detects_of_normal R p P₀ (hm p) (hn p.val)⟩
end Metric

section Measured
variable {Z : SchFT ℂ} {D : Set Z.X} {r : ℕ}
  {E N K : ModSh.{0,0,0} Z.X.𝒪} (Q : BlockMetric D N)

/-- A condition on the ambient comparison, not on any image or its rank.
    It will be discharged for the actual terminal comparison below. -/
structure Admissible : Prop where
  bc : Q.map.IsBC
  detects : ∀ p : Off D, Detects (Q.readout p)

theorem admissible_mk {k : ℕ} (R : GeneralSNC.Descent.System D k)
    {P B : ModSh.{0,0,0} (HolSheaf Z.ratPt)} (e : P.Hom R.bundle) (q : P.Hom B)
    (hq : ∀ z, Surjective (q z)) (u : ModSh.Map (Z.π.anHolMap cxPt) N B) (hu : u.IsBC)
    (he : FaithfulStep R e) :
    Admissible (BlockMetric.mk k R P B e q hq u) :=
  ⟨hu,fun p ↦ quotient_detects R e q hq p (he.detects p)⟩

variable {j : E.Hom N} {v : Fin r → E.Raw} {p : Off D}

theorem Adapted.independent (hQ : Admissible Q) (h : Adapted j v p.val.val.support) :
    LinearIndependent ℂ (GramBound.columns j Q.map Q.readout p (fun i ↦ v i p.val.val.support)) := by
  classical
  obtain ⟨_,_,κ,hκ,b,hb⟩ := h
  let := Fintype.ofFinite κ
  have hi := (hQ.detects p).independent (residue_onto p.val) ((hQ.bc p.val).basis b)
  have ht := hi.comp Sum.inl Sum.inl_injective
  have eq : GramBound.columns j Q.map Q.readout p (fun i ↦ v i p.val.val.support) =
      (fun i ↦ Q.readout p (((hQ.bc p.val).basis b) i)) ∘ Sum.inl := by
    funext i
    rw [Function.comp_apply, IsBC.basis_apply]
    exact congrArg (fun t : N p.val.val.support ↦ Q.readout p (Q.map p.val t)) (hb i).symm
  rw [eq]
  exact ht

/-- The same columns span the entire measured image, including all
    combinations with coefficients in the analytic local ring. -/
theorem Adapted.span {S : N.Sub} (hj : j.range = S) (h : Adapted j v p.val.val.support) :
    fibreSpan Q.map Q.readout S p = Submodule.span ℂ (Set.range
      (GramBound.columns j Q.map Q.readout p (fun i ↦ v i p.val.val.support))) := by
  rw [fibreSpan_eq j Q.map Q.readout S hj p]
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro _ ⟨t,rfl⟩
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (Z.X.𝒪 p.val.val.support)
      (v := fun i ↦ v i p.val.val.support) (x := t)).mp (by rw [h.2.1]; exact Submodule.mem_top)
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun i ↦ p.val.val.evalOs (c i),?_⟩
    change _ = read Q.map p.val (Q.readout p) (j p.val.val.support (∑ i, c i • v i p.val.val.support))
    simp only [map_sum, map_smul, map_smulₛₗ]
    rfl
  · rintro _ ⟨i,rfl⟩
    exact ⟨v i p.val.val.support,rfl⟩

theorem Adapted.rank_eq (hQ : Admissible Q) {S : N.Sub} (hj : j.range = S)
    (h : Adapted j v p.val.val.support) : Q.rankAt S p = r := by
  rw [BlockMetric.rankAt, h.span Q hj, finrank_span_eq_card (h.independent Q hQ), Fintype.card_fin]

theorem Adapted.det_ne_zero (hQ : Admissible Q) (h : Adapted j v p.val.val.support) :
    (GramBound.matrix j Q.map Q.readout v p.val).det ≠ 0 := by
  rw [GramBound.matrix,dite_eq_left p.property]
  exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (h.independent Q hQ)

variable [IsIntegral Z.X] [Smooth Z.π]

theorem Adapted.positive (hQ : Admissible Q) (hE : E.FT) (hr : genericRank E = r) (hN : N.VB)
    (h : Adapted j v p.val.val.support) : 0 < Q.value j hE hr hN p 1 :=
  GramBound.density_pos_of_independent j Q.map Q.readout hE hr hN p (h.independent Q hQ)

/-- One Zariski open in the complement of the boundary. Both kinds of
    density are recorded, along with actual complex points in the open. -/
structure GoodOpen (D : Set Z.X) (U : Set Z.X) : Prop where
  op : IsOpen U
  nonempty : U.Nonempty
  off : U ⊆ Dᶜ
  dense : Dense U
  complex_dense : Dense {z : Z.ratPt | z.val.support ∈ U}
  point : ∃ p : Off D, p.val.val.support ∈ U

omit [Smooth Z.π] in
theorem good_open {P : Z.X → Prop} (hd : SNC Z.π D)
    (h : ∀ᶠ x in 𝓝 (genericPoint Z.X), P x) :
    ∃ U : Set Z.X, GoodOpen D U ∧ ∀ x ∈ U, P x := by
  have hg : genericPoint Z.X ∈ Dᶜ := (genericPoint_spec Z.X).mem_open_set_iff
    hd.isClosed.isOpen_compl |>.mpr (by rw [Set.univ_inter]; exact hd.dense_compl.nonempty)
  obtain ⟨U,hu,ho,hx⟩ := mem_nhds_iff.mp (h.and (hd.isClosed.isOpen_compl.mem_nhds hg))
  have hn : U.Nonempty := ⟨_,hx⟩
  have hf : U ⊆ Dᶜ := fun _ hx ↦ (hu hx).2
  obtain ⟨z,hz⟩ := SFT.exists_ratPt_mem (X := Z) hn ho.isLocallyClosed
  exact ⟨U,⟨ho,hn,hf,ho.dense hn,Z.dense_complex_pt_open (Sp.pt (.id ℂ)) ho (ho.dense hn),
    ⟨⟨z,hf hz⟩,hz⟩⟩,fun _ hx ↦ (hu hx).1⟩

omit [Smooth Z.π] in
/-- Neither the rank on the complement nor analyticity of a determinant
    is assumed. The adapted algebraic columns work on the whole open. -/
theorem rank_open (hQ : Admissible Q) (i : E.Hom N) (S : N.Sub) (hs : i.range = S)
    (he : E.FTAt (genericPoint Z.X)) (hn : N.FPAt (genericPoint Z.X))
    (hr : genericRank E = r) (hi : Injective (i (genericPoint Z.X))) :
    ∃ (U : Set Z.X) (w : Fin r → E.Raw), GoodOpen D U ∧ (∀ x ∈ U, Adapted i w x) ∧
      ∀ p : Off D, p.val.val.support ∈ U → Q.rankAt S p = r ∧
        (GramBound.matrix i Q.map Q.readout w p.val).det ≠ 0 := by
  obtain ⟨w,hw⟩ := generic_adapted i he hn hr hi
  obtain ⟨U,hU,hu⟩ := good_open Q.R.snc hw
  exact ⟨U,w,hU,hu,fun p hp ↦ ⟨(hu _ hp).rank_eq Q hQ hs, (hu _ hp).det_ne_zero Q hQ⟩⟩

/-- On a common algebraic open, both images agree as measured subspaces,
    have their generic dimension, and both unit densities are positive.
    The comparison of determinant lines is nonzero there as well. -/
theorem pair_open (hQ : Admissible Q) (i : E.Hom K) (m : K.Hom N) (S : N.Sub)
    (hs : (m.comp (saturation i).subtype).range = S)
    (he : E.FT) (hk : (saturation i).mod.FT) (hn : N.VB)
    (hr : genericRank E = r) (hrk : genericRank (saturation i).mod = r)
    (hi : Injective ((m.comp i) (genericPoint Z.X))) :
    ∃ U : Set Z.X, GoodOpen D U ∧ (∀ x ∈ U, Surjective (toSaturation i x)) ∧
      ∀ p : Off D, p.val.val.support ∈ U →
        fibreSpan Q.map Q.readout (m.comp i).range p = fibreSpan Q.map Q.readout S p ∧
        Q.rankAt (m.comp i).range p = r ∧ Q.rankAt S p = r ∧
        0 < Q.value (m.comp i) he hr hn p 1 ∧
        0 < Q.value (m.comp (saturation i).subtype) hk hrk hn p 1 ∧
        p.val.val.evalOs (detArrow Z.π he hk hr hrk (toSaturation i) p.val.val.support
          (1 : Z.X.𝒪 p.val.val.support)) ≠ 0 := by
  obtain ⟨v,hv⟩ := generic_pair i m (he _) (hn.fp _) (hk _) hr hi
  obtain ⟨U,hU,hu⟩ := good_open Q.R.snc hv
  refine ⟨U,hU,fun _ hx ↦ (hu _ hx).2.1,fun p hp ↦ ?_⟩
  obtain ⟨a,_,b⟩ := hu _ hp
  have ha := a.positive Q hQ he hr hn (p := p)
  refine ⟨?_,a.rank_eq Q hQ rfl,b.rank_eq Q hQ hs,ha,b.positive Q hQ hk hrk hn,?_⟩
  · exact (a.span Q rfl (p := p)).trans (b.span Q hs (p := p)).symm
  · intro hz
    have h := Q.compare he hr hn m i hk hrk p 1
    unfold BlockMetric.ComparisonAt at h
    rw [h,hz,norm_zero,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] at ha
    exact lt_irrefl _ ha
end Measured

open GeneralSNC PolyDisc

theorem hodgeMeter_injective {k : ℕ} {M : Model (Cn k)} (Q : Flag M) :
    Injective (hodgeMeter Q) :=
  (exists_hodge_coordinates Q (finrank_fin_fun ℂ)).choose.injective

theorem generalMeter_injective {n k : ℕ} {M : Model (Cn k)} {T : Fin n → Module.End ℂ (Cn k)}
    (hc : ∀ i j, Commute (T i) (T j)) (hspec : ∀ χ : GeneralSNC.Character T, ∀ i, ‖χ.val i‖ = 1)
    (A : Finset (Fin n)) (q : Cn n → Flag M) (t : Cn n) :
    Injective (generalMeter hc hspec A q t) :=
  (hodgeMeter_injective (q (logBranch A t))).comp (fullGauge hc hspec A (logBranch A t)).injective

end Positive.Active.Deng.SatSingular.GramImage.OpenRank

open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
  WindowCompletion.inc FinitePatch.et FinitePatch.inc FinitePatch.sm SelectedFrame.Restriction.top
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "N₁" => Chain.piece (Chain.ofGrading C₁) k₁
local notation "K₁" => X.T.lastSaturation C₁ i₁ hi₁ hL hB
local notation "ι₁" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁))
  (ModSh.Sub.subtype K₁)
open Deng.AlgebraicBlocks Deng.BlockRead Deng.SatSingular.GramImage
local notation "Z₁" => X.T.B.Z
local notation "Δ" => (Set.range X.T.B.w.hom)ᶜ
local notation "𝒮" => X.r.generalSystem h X.T.B
variable (j : ℤ) (hb : X.WeightBounds h j) (ht : X.WeightTop h j)
variable (ha : ((X.weightData h j hb ht).flag).Ambient)
variable (θ : ((X.weightData h j hb ht).flag).Arrows X.T.B.boundary.divisor)
variable (c : X.BlockComparison h (((X.weightData h j hb ht).flag).grading ha θ) A)
local notation "T₀" => AnalyticFlag.Nested.flag (X.weightData h j hb ht)
set_option backward.isDefEq.respectTransparency true
local notation "W₁" => A.weightMatch hu j hb ht ha θ c
local notation "a₁" => weightEmbedding (X := X) (h := h) j hb ht (BlockRead.Matched.index W₁)
local notation "q₁" => AnalyticFlag.blockProjection T₀ (BlockRead.Matched.index W₁)
local notation "hK" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hrK" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB
local notation "hN" => SatKernel.graded_piece_vb_all C₁ hB k₁
local notation "hI" => ModSh.FP.ft (X.T.lastImage_fp C₁ i₁ hi₁ hL hB)
local notation "ι₀" => ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁
local notation "Q₁" => A.terminalMetric hu j hb ht ha θ c
local notation "sD" => BlockMetric.value ι₁ Q₁ hK hrK hN
local notation "iD" => BlockMetric.value ι₀ Q₁ hI (r := R₁) rfl hN
open OpenRank GramTransition PolyDisc

-- Keep the chosen charts opaque during elaboration of the incidence comparisons.
attribute [local irreducible] generalChart
private theorem center_meter_injective (p : Off Δ) :
    Injective (((𝒮).chart p.val).meter p.val) := by
  let Y := X.r.generalChart h X.T.B p.val
  exact generalMeter_injective Y.m.commute Y.m.character_unit (normalAxes Y.n Y.C.dim) Y.m.q (Y.t p.val)

attribute [local irreducible] generalSystem
/-- The genuine zero-weight embedding at any index of the window
    detects residues on the open sheet, before taking the block quotient. -/
theorem weightEmbedding_detects (i : Fin (l+2)) :
    FaithfulStep (𝒮) (weightEmbedding (X := X) (h := h) j hb ht i) := by
  delta weightEmbedding
  have hpro := faithful_prolong (𝒮) (X.r.generalFibreStep h X.T.B (j + (i.val : ℤ)))
    (center_meter_injective (X := X) (h := h))
    (fun x ↦ (X.r.generalChart h X.T.B x).m.rankAtCenter (j + (i.val : ℤ)))
    (fun x ↦ X.r.generalFlag_normal h X.T.B _ x (X.weight_bound h j hb i x))
  exact hpro

/-- No fibre or metric nondegeneracy hypothesis on the contracted image. -/
theorem terminalMetric_admissible : Admissible Q₁ := by
  delta terminalMetric
  have ha₁ := admissible_mk (𝒮) (a₁) (q₁).1 (q₁).2 (W₁).u (W₁).source
    (weightEmbedding_detects (X := X) (h := h) j hb ht (W₁).index)
  exact ha₁

/-- The last contraction and its saturation in the terminal kernel.
    Agreement and nondegeneracy hold on the *same* nonempty algebraic
    open of the sheet. No assertion is made on the exceptional locus. -/
theorem terminal_image_open_rank :
    ∃ U : Set (Z₁).X, GoodOpen Δ U ∧ (∀ x ∈ U, Surjective (toSaturation j₁ x)) ∧
      ∀ p : Off Δ, p.val.val.support ∈ U →
        fibreSpan (Q₁).map (Q₁).readout (ι₀).range p = fibreSpan (Q₁).map (Q₁).readout S₁ p ∧
        (Q₁).rankAt (ι₀).range p = R₁ ∧ (Q₁).rankAt S₁ p = R₁ ∧
        0 < (iD) p 1 ∧ 0 < (sD) p 1 ∧
        p.val.val.evalOs (detArrow (Z₁).π hI hK (r := R₁) rfl hrK (toSaturation j₁)
          p.val.val.support (1 : (Z₁).X.𝒪 p.val.val.support)) ≠ 0 :=
  pair_open (Q₁) (A.terminalMetric_admissible hu j hb ht ha θ c) j₁ (θ₁).ker.subtype S₁
    (X.T.lastSaturation_ambient C₁ i₁ hi₁ hL hB) hI hK hN (r := R₁) rfl hrK
    (((θ₁).ker.subtype_injective _).comp (X.T.lastInclusion_injective C₁ i₁ hi₁ hL hB _))

#print axioms generic_adapted
#print axioms Detects.quotient
#print axioms prolonged_detects
#print axioms rank_open
#print axioms pair_open
#print axioms weightEmbedding_detects
#print axioms terminalMetric_admissible
#print axioms terminal_image_open_rank
end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
