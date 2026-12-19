import DengDetExtension

/-! # Saturated terminal Higgs images and generation of their inverse determinants

The ambient saturation is taken in the Hodge piece, before restricting to
its Higgs kernel. For the determinant estimate we only restrict duals at the
generic point. Global reflexive symmetric sections are evaluated by the hull
pairing; independently alternating the columns of a rectangle of evaluations
produces a section of a determinant power. Regularity is checked at DVRs.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open scoped TensorProduct
namespace Positive.Active.Deng
open KernelSym TorsionDet Higgs
set_option maxHeartbeats 2600000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false

namespace SatKernel
section Rectangle
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V] {d r : ℕ}

abbrev Row (R V : Type) [CommRing R] [AddCommGroup V] [Module R V] (d : ℕ) :=
  MultilinearMap R (fun _ : Fin d ↦ V) R

private def rowEval (R : Type) [CommRing R] [Module R V] (v : Fin d → V) :
    Row R V d →ₗ[R] R where
  toFun f := f v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def productRow (f : Fin d → Dual R V) : Row R V d :=
  (MultilinearMap.mkPiRing R (Fin d) (1 : R)).compLinearMap f

private lemma productRow_apply (f : Fin d → Dual R V) (v : Fin d → V) :
    productRow f v = ∏ j, f j (v j) := by
  simp only [productRow, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]

private lemma row_span (b : Basis (Fin r) R V) (d : ℕ) :
    Submodule.span R (Set.range (fun j : Fin d → Fin r ↦ productRow (b.coord ∘ j))) = ⊤ := by
  refine top_unique fun f _ ↦ ?_
  have h : f = ∑ j : Fin d → Fin r, f (b ∘ j) • productRow (b.coord ∘ j) := by
    ext v
    have he := f.map_sum (α := fun _ ↦ Fin r) (fun i k ↦ b.repr (v i) k • b k)
    simp only [b.sum_repr] at he
    rw [he, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [f.map_smul_univ (fun i ↦ b.repr (v i) (j i)) (fun i ↦ b (j i)),
      smul_apply, productRow_apply, smul_eq_mul, smul_eq_mul, mul_comm]
    rfl
  rw [h]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

private def sign (σ : Fin d → Equiv.Perm (Fin r)) : ℤˣ := ∏ j, Equiv.Perm.sign (σ j)

/-- One independent permutation per column; this is multilinear in the rows. -/
def rectangle (R : Type) [CommRing R] [Module R V] (d : ℕ) (v : Fin r → V) :
    MultilinearMap R (fun _ : Fin r ↦ Row R V d) R :=
  ∑ σ : Fin d → Equiv.Perm (Fin r), sign σ •
    ((MultilinearMap.mkPiRing R (Fin r) (1 : R)).compLinearMap
      fun i ↦ rowEval R (fun j ↦ v (σ j i)))

private lemma rectangle_apply (v : Fin r → V) (q : Fin r → Row R V d) :
    rectangle R d v q = ∑ σ : Fin d → Equiv.Perm (Fin r),
      sign σ • (∏ i, q i (fun j ↦ v (σ j i))) := by
  simp only [rectangle, sum_apply, smul_apply,
    MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
    smul_eq_mul, mul_one, rowEval, LinearMap.coe_mk, AddHom.coe_mk]

private lemma rectangle_product (v : Fin r → V) (f : Fin r → Fin d → Dual R V) :
    rectangle R d v (fun i ↦ productRow (f i)) =
      ∏ j, (MultilinearMap.alternatization (productRow (fun i ↦ f i j))) v := by
  simp only [rectangle_apply, productRow_apply, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [sign, Units.smul_def, Units.coe_prod, zsmul_eq_mul, Int.cast_prod,
    Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i j ↦ f i j (v (σ j i)))]

/-- The rectangle transforms by the d-th power of the change-of-frame determinant,
including on dependent tuples. No symmetry of the rows is needed here. -/
theorem rectangle_change (b : Basis (Fin r) R V) (v : Fin r → V) :
    rectangle R d v = b.det v ^ d • rectangle R d b := by
  refine MultilinearMap.ext_of_span_eq_top (γ := fun _ ↦ Fin d → Fin r)
    (g := fun {_} j ↦ productRow (b.coord ∘ j)) (fun _ ↦ row_span b d) ?_
  intro a
  rw [smul_apply, rectangle_product, rectangle_product]
  have h (m : Row R V r) : (MultilinearMap.alternatization m) v =
      b.det v * (MultilinearMap.alternatization m) b := by
    rw [mul_comm]
    exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b _) v
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

private theorem rectangle_coord (b : Basis (Fin r) R V) (d : ℕ) :
    rectangle R d b (fun i ↦ productRow (fun _ ↦ b.coord i)) = 1 := by
  rw [rectangle_product]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rw [← b.det_self, Basis.det_apply, ← Matrix.det_transpose, Matrix.det_apply',
    MultilinearMap.alternatization_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MultilinearMap.domDomCongr_apply, productRow_apply, Units.smul_def, zsmul_eq_mul]
  rfl

end Rectangle

variable {X : Scheme.{0}} [IsIntegral X] {E K M N : ModSh.{0,0,0} X.𝒪}
  {H T : X.Line} {r d k : ℕ}
local notation "η" => genericPoint X

/-- Annihilation on the generic range suffices, provided the **target**
has no generically invisible germs. No finiteness of the source is needed. -/
theorem saturation_le_ker (θ : M.Hom N) (j : E.Hom M)
    (hN : ∀ x, Injective ((genericGen x).actMod N)) (hz : ∀ v, θ η (j η v) = 0) :
    saturation j ≤ θ.ker := by
  refine ModSh.Sub.le_def.mpr fun x v hv ↦ ?_
  obtain ⟨w, hw⟩ := hv
  change θ x v = 0
  obtain ⟨s, hs, rfl⟩ := M.exists_regAt v
  apply hN x
  change j η w = (genericGen x).actMod M (s x) at hw
  rw [(genericGen x).actMod_regAt hs] at hw
  rw [map_zero]
  refine ((genericGen x).actMod_regAt (θ.regAt hs)).trans ?_
  change θ η (s η) = 0
  rw [← hw, hz]

omit [IsIntegral X] in
private theorem contract_natural (j : K.Hom E) (hM : M.VB) (x : X)
    (z : (K.tensor M) x) (f : cotDual hM x) :
    contractRight E hM x ((j.tensor (.id M)) x z) f = j x (contractRight K hM x z f) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | tmul a b =>
    rw [ModSh.Hom.tensor_stalk, TensorProduct.map_tmul, contractRight_tmul,
      contractRight_tmul, map_smul]
    rfl

/-- Saturate the contractions of the actual iterate in the full graded
piece, not in an already chosen kernel. The next iterate alone must vanish. -/
theorem iterate_saturation_le_ker (C : Chain M E) (i : H.toMod.Hom E) (hM : M.VB)
    (hz : C.κ i (k+1) = 0)
    (ht : ∀ x, Injective ((genericGen x).actMod ((C.piece (k+1)).tensor M))) :
    saturation (sliceInclusion (power_vb hM k) (C.κ i k)) ≤ (C.θ k).ker := by
  obtain ⟨u, hu⟩ := C.last_factor i hM hz
  apply saturation_le_ker _ _ ht
  intro v
  obtain ⟨f, rfl⟩ := sliceProjection_surjective (power_vb hM k) (C.κ i k) η v
  rw [sliceProjection_apply]
  change C.θ k η (contractRight _ (power_vb hM k) η (C.κ i k η _) f) = 0
  rw [← hu, ModSh.Hom.comp_stalk, LinearMap.comp_apply, contract_natural]
  exact (contractRight _ (power_vb hM k) η (ModSh.lineCoeff u η) f).property

/-- For a finitely presented target the ordinary stalkwise torsion-free
condition suffices. Apply the saturation criterion to its zero endomorphism. -/
theorem gen_injective_of_torsionFree (hN : N.FP)
    (ht : ∀ x, Module.IsTorsionFree (X.𝒪 x) (N x)) (x : X) :
    Injective ((genericGen x).actMod N) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ ?_
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  have h : v ∈ (saturation (0 : N.Hom N)).stalk x := ⟨0, (map_zero _).trans hv.symm⟩
  obtain ⟨a, ha, w, hw⟩ := (mem_saturation_iff (0 : N.Hom N) hN.ft hN x v).mp h
  exact ((isTorsionFree_iff_smul_eq_zero.mp (ht x)) a v (by rw [← hw]; rfl)).resolve_left ha

theorem iterate_saturation_of_torsionFree (C : Chain M E) (i : H.toMod.Hom E) (hM : M.VB)
    (hz : C.κ i (k+1) = 0) (hN : ((C.piece (k+1)).tensor M).FP)
    (ht : ∀ x, Module.IsTorsionFree (X.𝒪 x) (((C.piece (k+1)).tensor M) x)) :
    saturation (sliceInclusion (power_vb hM k) (C.κ i k)) ≤ (C.θ k).ker :=
  iterate_saturation_le_ker C i hM hz (gen_injective_of_torsionFree hN ht)

/-- The graded chain repeats the bottom piece; no additional bundle
hypothesis is needed when the last iterate is already at the bottom. -/
theorem graded_piece_vb_all (C : Grading M E)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB) (k : ℕ) :
    ((Chain.ofGrading C).piece k).VB := by
  induction C generalizing k with
  | last a =>
    cases k with
    | zero => exact a.hE.vb
    | succ k => cases k <;> exact hb
  | cons a t ih =>
    cases k with
    | zero => exact a.hE.vb
    | succ k => exact ih hb k

/-- In particular, the log-Higgs target is torsion-free when its next
piece is a bundle. Nothing is assumed about the saturated image. -/
theorem last_log_saturation_le_ker {π : X ⟶ Sp ℂ} {D : Set X} {n : ℕ}
    (h : SNCN π D n) (C : Chain (logCotangent π D) E) (i : H.toMod.Hom E)
    (hk : C.Last i k) (ht : (C.piece (k+1)).VB) :
    saturation (sliceInclusion (power_vb h.logCot.vb k) (C.κ i k)) ≤ (C.θ k).ker :=
  iterate_saturation_le_ker C i h.logCot.vb (hk.2.2 _ (Nat.lt_succ_self k))
    (fun x ↦ (ht.tensor h.logCot.vb x).generic_injective)

section Restrict
/-- Restriction to the image is surjective on the dual **generic stalk**.
This is not a claim that the map of dual sheaves is an epimorphism. -/
theorem restrict_dual_surjective (j : E.Hom K) (hj : Injective (j η)) :
    Surjective (fun f : Dual (X.𝒪 η) (K η) ↦ f.comp (j η)) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective (j η) (LinearMap.ker_eq_bot.mpr hj)
  intro f
  exact ⟨f.comp p, by change (f.comp p).comp (j η) = f; rw [LinearMap.comp_assoc, hp, LinearMap.comp_id]⟩

section Transport

/-- Push global sections along the sheaf map. Only the generic stalk has
to be surjective; the sections are not lifted on a smaller open. -/
theorem generated_of_surjective (u : M.Hom N) (hu : Surjective (u η))
    (hg : GeneratedAtGeneric M) : GeneratedAtGeneric N := by
  refine top_unique fun n _ ↦ ?_
  obtain ⟨m, rfl⟩ := hu n
  have hm := hg.ge (Submodule.mem_top (R := X.𝒪 η) (x := m))
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (u η) hm)
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact ⟨u.toSheets.comp a, rfl⟩

private theorem onto_hull (h : M.FP) (hd : (h.ihom X.𝒪.self).FP) :
    Surjective (intoHull h hd η) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (h.ft η).finite
  exact (Module.bijective_dual_eval (X.𝒪 η) (M η)).surjective

/-- Ordinary generation implies generation of the double dual, not conversely. -/
theorem generated_hull (h : M.FP) (hd : (h.ihom X.𝒪.self).FP)
    (hg : GeneratedAtGeneric (M.twist T)) : GeneratedAtGeneric ((hull h hd).twist T) :=
  generated_of_surjective ((intoHull h hd).twist T) (onto_hull h hd) hg

omit [IsIntegral X] in
private def pullDual (h : M.FP) (k : N.FP) (u : M.Hom N) :
    (k.ihom X.𝒪.self).Hom (h.ihom X.𝒪.self) :=
  h.curry ((k.eval X.𝒪.self).precomp (.id _) u)

/-- Push sections by the double transpose, using reflexivity only at the generic point. -/
theorem generated_hull_map (h : M.FP) (hd : (h.ihom X.𝒪.self).FP)
    (k : N.FP) (kd : (k.ihom X.𝒪.self).FP) (u : M.Hom N) (hu : Surjective (u η))
    (hg : GeneratedAtGeneric ((hull h hd).twist T)) :
    GeneratedAtGeneric ((hull k kd).twist T) := by
  let w := pullDual kd hd (pullDual h k u)
  apply generated_of_surjective (w.twist T) _ hg
  intro v
  obtain ⟨n, rfl⟩ := onto_hull k kd v
  obtain ⟨m, rfl⟩ := hu n
  exact ⟨intoHull h hd η m, rfl⟩

/-- Descend to the symmetric quotient as a sheaf map. At the generic stalk
lift each factor of a pure product, then use that these products span. -/
theorem sym_surjective (u : M.Hom N) (hu : Surjective (u η)) (d : ℕ) :
    ∃ v : (symSheaf M d).Hom (symSheaf N d), Surjective (v η) := by
  let F := (quotient N d).precomp fun _ ↦ u
  have hp (x : X) (σ : Equiv.Perm (Fin d)) (v : Fin d → M x) : F x (v ∘ σ) = F x v :=
    SymmetricPower.tprod_equiv σ (fun i ↦ u x (v i))
  obtain ⟨v, hv, _⟩ := existsUnique_lift M d F hp
  refine ⟨v, LinearMap.range_eq_top.mp (top_unique ?_)⟩
  rw [← SymmetricPower.span_tprod_eq_top (X.𝒪 η) (Fin d) (N η)]
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  choose w hw using fun i ↦ hu (z i)
  refine ⟨SymmetricPower.tprod (X.𝒪 η) w, ?_⟩
  have he := congrArg (fun f : ModSh.Multi (fun _ : Fin d ↦ M) (symSheaf N d) ↦ f η w) hv
  change v η (SymmetricPower.tprod (X.𝒪 η) w) =
    SymmetricPower.tprod (X.𝒪 η) (fun i ↦ u η (w i)) at he
  rw [funext hw] at he
  exact he

variable [IsLocallyNoetherian X]

/-- Generic generation of ordinary twisted symmetric powers is sufficient. -/
theorem powerSpans_of_sym_generation (hK : K.FP)
    (hg : ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
      GeneratedAtGeneric ((symSheaf (hK.ihom X.𝒪.self) (s*b)).twist (T^b))) :
    PowerSpans hK T := by
  intro s hs
  obtain ⟨b, hb, h⟩ := hg s hs
  refine ⟨b, hb, spansOpen_of_point η (((dualPower_fp hK (s*b)).twist (T^b)).ft η) ?_⟩
  exact generated_hull (symSheaf_fp (dual_fp hK) _) (dual_fp _) h

/-- One fixed degree and twist transfer to the dual of a generically embedded sheaf. -/
theorem dualPower_generated_of_injective (hE : E.FP) {hK : K.FP} (j : E.Hom K)
    (hj : Injective (j η)) (hg : GeneratedAtGeneric ((dualPower hK d).twist T)) :
    GeneratedAtGeneric ((dualPower hE d).twist T) := by
  obtain ⟨v, hv⟩ := sym_surjective (pullDual hE hK j) (restrict_dual_surjective j hj) d
  exact generated_hull_map (symSheaf_fp (dual_fp hK) _) (dual_fp _)
    (symSheaf_fp (dual_fp hE) _) (dual_fp _) v hv hg

/-- Transfer the actual open-generation property, with the same twist and denominators. -/
theorem powerSpans_of_injective (hE : E.FP) {hK : K.FP} (j : E.Hom K)
    (hj : Injective (j η)) (hg : PowerSpans hK T) : PowerSpans hE T := by
  intro s hs
  obtain ⟨b, hb, h⟩ := hg s hs
  refine ⟨b, hb, spansOpen_of_point η (((dualPower_fp hE (s*b)).twist (T^b)).ft η) ?_⟩
  exact dualPower_generated_of_injective hE j hj h.generic

theorem weakDual_of_injective (hE : E.FP) (j : E.Hom K) (hj : Injective (j η))
    (hg : WeakDual K) : WeakDual E := by
  obtain ⟨hK, h⟩ := hg
  apply (weakDual_iff_powerSpans hE).mpr
  exact fun L hL ↦ powerSpans_of_injective hE j hj
    ((weakDual_iff_powerSpans hK).mp ⟨hK, h⟩ L hL)

end Transport

private def restrictRow (j : E.Hom K) (d : ℕ) (x : X) :
    Dual (X.𝒪 x) (symSheaf K d x) →ₗ[X.𝒪 x] Row (X.𝒪 x) (E x) d where
  toFun l := l.compMultilinearMap ((quotient K d x).compLinearMap (fun _ ↦ j x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def restrictForm (j : E.Hom K) (q : (symSheaf K d).Hom T.toMod) :
    ModSh.Multi (fun _ : Fin d ↦ E) T.toMod :=
  ((quotient K d).postcomp q).precomp fun _ ↦ j

private lemma pure_row_mem [CharZero X.Fn] (j : E.Hom K) (hj : Injective (j η))
    (hK : K.FP) (hp : (symSheaf (hK.ihom X.𝒪.self) d).FP) (hd : (hp.ihom X.𝒪.self).FP)
    (hg : GeneratedAtGeneric ((hull hp hd).twist T)) (f : Dual (X.𝒪 η) (E η)) :
    productRow (fun _ : Fin d ↦ f) ∈ Submodule.span (X.𝒪 η)
      (Set.range fun q : (symSheaf K d).Hom T.toMod ↦ restrictRow j d η (q η)) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨g, rfl⟩ := restrict_dual_surjective j hj f
  let e := hK.eval X.𝒪.self
  let z : Sym[X.𝒪 η]^d ((hK.ihom X.𝒪.self) η) := SymmetricPower.tprod (X.𝒪 η) (fun _ ↦ g)
  have hn : (d.factorial : X.𝒪 η) ≠ 0 :=
    (show (d.factorial : X.Fn) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply (Submodule.smul_mem_iff _ hn).mp
  have h : (d.factorial : X.𝒪 η) • productRow (fun _ : Fin d ↦ g.comp (j η)) =
      restrictRow j d η (pairing e d η z) := by
    ext v
    rw [smul_apply, productRow_apply, smul_eq_mul]
    change _ = matchPair d (e η) z (SymmetricPower.tprod (X.𝒪 η) (fun i ↦ j η (v i)))
    unfold z
    rw [matchPair_tprod]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
    rfl
  rw [h]
  have hz := span_of_hull (pairing e d) hp hd T hg z
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (restrictRow j d η) hz)
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨q, rfl⟩

end Restrict

private lemma test_span {R V α : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (p : MultilinearMap R (fun _ : Fin r ↦ V) R) (g : α → V) (v : Fin r → V)
    (hv : ∀ i, v i ∈ Submodule.span R (Set.range g)) (hn : p v ≠ 0) :
    ∃ a : Fin r → α, p (g ∘ a) ≠ 0 := by
  let S := Submodule.span R (Set.range g)
  let t : α → S := fun a ↦ ⟨g a, Submodule.subset_span ⟨a, rfl⟩⟩
  have ht : Submodule.span R (Set.range t) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype]
    rfl
  by_contra! h
  have he : p.compLinearMap (fun _ ↦ S.subtype) = 0 :=
    MultilinearMap.ext_of_span_eq_top (γ := fun _ ↦ α) (g := fun {_} ↦ t)
      (fun _ ↦ ht) fun a ↦ h a
  exact hn (DFunLike.congr_fun he (fun i ↦ (⟨v i, hv i⟩ : S)))

/-- Global line-valued rows whose alternating rectangle is nonzero. They
need not form a frame, nor need any global section lift through the hull. -/
theorem exists_rows [CharZero X.Fn] (j : E.Hom K) (hj : Injective (j η))
    (hK : K.FP) (hp : (symSheaf (hK.ihom X.𝒪.self) d).FP) (hd : (hp.ihom X.𝒪.self).FP)
    (hg : GeneratedAtGeneric ((hull hp hd).twist T)) (b : Basis (Fin r) (X.𝒪 η) (E η)) :
    ∃ q : Fin r → ModSh.Multi (fun _ : Fin d ↦ E) T.toMod,
      rectangle (X.𝒪 η) d b (fun i ↦ q i η) ≠ 0 := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨a, ha⟩ := test_span (rectangle (X.𝒪 η) d b)
    (fun q : (symSheaf K d).Hom T.toMod ↦ restrictRow j d η (q η))
    (fun i ↦ productRow (fun _ ↦ b.coord i))
    (fun i ↦ pure_row_mem j hj hK hp hd hg (b.coord i))
    (by rw [rectangle_coord]; exact one_ne_zero)
  exact ⟨fun i ↦ restrictForm j (a i), ha⟩

section Regular
/-- Generization on a line includes the change of local trivialization. -/
private def genLine (T : X.Line) (x : X) : X.𝒪 x →+ X.𝒪 η :=
  ((genericGen x).actMod T.toMod).toAddMonoidHom

private lemma genLine_mul (L B : X.Line) (x : X) (u v : X.𝒪 x) :
    genLine (L * B) x (u * v) = genLine L x u * genLine B x v := by
  obtain ⟨a, ha, rfl⟩ := L.toMod.exists_regAt u
  obtain ⟨b, hb, rfl⟩ := B.toMod.exists_regAt v
  have h := (LineBundle.toMod_regAt.mp ha).mul (LineBundle.toMod_regAt.mp hb)
  refine ((genericGen x).actMod_regAt (LineBundle.toMod_regAt.mpr h)).trans ?_
  exact congrArg₂ (fun a b : X.𝒪 η ↦ a * b) ((genericGen x).actMod_regAt ha).symm
    ((genericGen x).actMod_regAt hb).symm

private lemma genLine_one (x : X) : genLine 1 x 1 = 1 :=
  (genericGen x).actMod_regAt (LineBundle.toMod_regAt.mpr (LineBundle.regAt_one X.𝒪 x))

private lemma genLine_prod {ι : Type} (L : X.Line) (x : X) (v : ι → X.𝒪 x) (s : Finset ι) :
    genLine (L ^ s.card) x (∏ i ∈ s, v i) = ∏ i ∈ s, genLine L x (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.card_empty, pow_zero, Finset.prod_empty, genLine_one]
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ', Finset.prod_insert ha, genLine_mul, ih,
      Finset.prod_insert ha]

private lemma genLine_pow (L : X.Line) (x : X) (v : X.𝒪 x) (d : ℕ) :
    genLine (L ^ d) x (v ^ d) = genLine L x v ^ d := by
  simpa only [Finset.card_univ, Fintype.card_fin, Finset.prod_const] using
    genLine_prod L x (fun _ : Fin d ↦ v) Finset.univ

private lemma gen_multi (q : ModSh.Multi (fun _ : Fin d ↦ E) T.toMod) (x : X) (v : Fin d → E x) :
    genLine T x (q x v) = q η (fun i ↦ (genericGen x).actMod E (v i)) := by
  choose s hs he using fun i ↦ E.exists_regAt (v i)
  rw [← funext he]
  simp only [fun i ↦ (genericGen x).actMod_regAt (hs i)]
  exact (genericGen x).actMod_regAt (q.regAt hs)

private lemma gen_rectangle (q : Fin r → ModSh.Multi (fun _ : Fin d ↦ E) T.toMod)
    (x : X) (v : Fin r → E x) :
    genLine (T ^ r) x (rectangle (X.𝒪 x) d v (fun i ↦ q i x)) =
      rectangle (X.𝒪 η) d (fun i ↦ (genericGen x).actMod E (v i)) (fun i ↦ q i η) := by
  rw [rectangle_apply, rectangle_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, map_zsmul]
  have h := genLine_prod T x (fun i ↦ q i x (fun j ↦ v (σ j i))) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h
  apply congrArg (fun a : X.𝒪 η ↦ (sign σ).val • a)
  exact h.trans (Finset.prod_congr rfl fun i _ ↦ gen_multi (q i) x (fun j ↦ v (σ j i)))

end Regular

section Determinant
variable {L : X.Line}

omit [IsIntegral X] in
/-- At a local ring, if the images of pure wedges span the line,
one of them has unit value. This does not require a basis of the source. -/
private lemma unit_wedge (a : (E.exterior r).Hom L.toMod) (x : X) (ha : Surjective (a x)) :
    ∃ v : Fin r → E x, IsUnit (show X.𝒪 x from a x (E.wedgeSh r x v)) := by
  let : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  let l : (E.exterior r) x →ₗ[X.𝒪 x] X.𝒪 x := a x
  by_contra! h
  have hm : (⊤ : Submodule (X.𝒪 x) ((E.exterior r) x)) ≤
      Submodule.comap l (IsLocalRing.maximalIdeal (X.𝒪 x)) := by
    rw [← Wedge.wedge_span (X.𝒪 x) (E x) r]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (h v)
  obtain ⟨w, hw⟩ := ha (show L.toMod x from (1 : X.𝒪 x))
  have hn : ¬IsUnit (l w) := hm (Submodule.mem_top (x := w))
  exact hn (by rw [show l w = 1 from hw]; exact isUnit_one)

private lemma gen_det (a : (E.exterior r).Hom L.toMod) (x : X) (v : Fin r → E x) :
    genLine L x (a x (E.wedgeSh r x v)) =
      a η (E.wedgeSh r η (fun i ↦ (genericGen x).actMod E (v i))) :=
  gen_multi ((E.wedgeSh r).toMulti.postcomp a) x v

private lemma det_change (a : (E.exterior r).Hom L.toMod)
    (b : Basis (Fin r) (X.𝒪 η) (E η)) (v : Fin r → E η) :
    a η (E.wedgeSh r η v) = b.det v * (show X.𝒪 η from a η (E.wedgeSh r η b)) := by
  let l : (E.exterior r) η →ₗ[X.𝒪 η] X.𝒪 η := a η
  rw [mul_comm]
  exact DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b
    (l.compAlternatingMap (E.wedgeSh r η))) v

private lemma det_basis_ne (a : (E.exterior r).Hom L.toMod) (ha : Surjective (a η))
    (b : Basis (Fin r) (X.𝒪 η) (E η)) : (show X.𝒪 η from a η (E.wedgeSh r η b)) ≠ 0 := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  obtain ⟨v, hv⟩ := unit_wedge a η ha
  intro h
  apply hv.ne_zero
  exact (det_change a b v).trans (by rw [h, mul_zero])

/-- Divide on a DVR using a unit value of the determinant. The numerator
and denominator generize in their respective lines, not as bare functions. -/
private lemma divide_gen (A B : X.Line) (x : X) (u v : X.𝒪 x) (hu : IsUnit u)
    (w : X.𝒪 η) (hw : genLine A x v = w * genLine B x u) :
    w ∈ Set.range ((genericGen x).actMod (A / B).toMod) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  obtain ⟨c, hc⟩ := (hu.dvd : u ∣ v)
  have hn : genLine B x u ≠ 0 := by
    intro hz
    apply hu.ne_zero
    exact (B.vb x).generic_injective (hz.trans (map_zero (genLine B x)).symm)
  refine ⟨c, ?_⟩
  change genLine (A / B) x c = w
  apply mul_right_cancel₀ hn
  rw [← genLine_mul, div_mul_cancel, ← hw, mul_comm c, ← hc]

end Determinant

section Effectivity
variable (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hr : genericRank E = r)
local notation "L₀" => detLine π hE hr
local notation "a₀" => detMap π hE hr

/-- A nonzero rectangle on a generic basis gives an actual section of the
quotient line. At every DVR we change to a tuple with unit determinant,
then use Hartogs on the line alone. -/
theorem eff_of_rectangle (b : Basis (Fin r) (X.𝒪 η) (E η))
    (q : Fin r → ModSh.Multi (fun _ : Fin d ↦ E) T.toMod)
    (hq : rectangle (X.𝒪 η) d b (fun i ↦ q i η) ≠ 0) : Eff (T ^ r / L₀ ^ d) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  have := LocallyOfFiniteType.isLocallyNoetherian π
  let m : X.𝒪 η := a₀ η (E.wedgeSh r η b)
  let n := rectangle (X.𝒪 η) d b (fun i ↦ q i η)
  let w := n / m ^ d
  have hm : m ≠ 0 := det_basis_ne a₀ (detMap_generic_bijective π hE hr).surjective b
  have hw : w ≠ 0 := div_ne_zero hq (pow_ne_zero _ hm)
  have hval (v : Fin r → E η) : rectangle (X.𝒪 η) d v (fun i ↦ q i η) =
      w * (show X.𝒪 η from a₀ η (E.wedgeSh r η v)) ^ d := by
    rw [rectangle_change b v, smul_apply, smul_eq_mul, det_change a₀ b v, mul_pow]
    change b.det v ^ d * n = w * (b.det v ^ d * m ^ d)
    rw [mul_left_comm, show w * m ^ d = n from div_mul_cancel₀ _ (pow_ne_zero _ hm)]
  have hreg (x : X) (hx : IsDiscreteValuationRing (X.Os x)) :
      w ∈ Set.range ((genericGen x).actMod (T ^ r / L₀ ^ d).toMod) := by
    obtain ⟨v, hv⟩ := unit_wedge a₀ x (detMap_surjective_of_pid π hE hr x)
    apply divide_gen (T ^ r) (L₀ ^ d) x _ (rectangle (X.𝒪 x) d v (fun i ↦ q i x)) (hv.pow d) w
    rw [gen_rectangle q x v, genLine_pow, gen_det]
    exact hval _
  obtain ⟨s, hs, he⟩ := (T ^ r / L₀ ^ d).vb.exists_of_dvr
    (fun x ↦ (inferInstance : IsNoetherianRing (X.presheaf.stalk x))) (normal_of_smooth π) w hreg
  refine ⟨s, fun x ↦ LineBundle.toMod_regAt.mp (hs (Set.mem_univ x)), η, ?_⟩
  change IsUnit (show X.𝒪 η from s η)
  exact (show (s η : X.𝒪 η) = w from he).symm ▸ isUnit_iff_ne_zero.mpr hw

/-- One twisted generation test yields the exact ratio with twist exponent
`r` and determinant exponent `d`, not the rank of the full kernel. -/
theorem eff_of_generated (j : E.Hom K) (hj : Injective (j η))
    (hK : K.FP) (hp : (symSheaf (hK.ihom X.𝒪.self) d).FP) (hd : (hp.ihom X.𝒪.self).FP)
    (hg : GeneratedAtGeneric ((hull hp hd).twist T)) : Eff (T ^ r / L₀ ^ d) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE η).finite
  have : CharZero X.Fn := charZero_of_injective_ringHom π.spFn.injective
  let b := finBasisOfFinrankEq (X.𝒪 η) (E η) hr
  obtain ⟨q, hq⟩ := exists_rows j hj hK hp hd hg b
  exact eff_of_rectangle π hE hr b q hq

/-- The error twist `T ^ r` is fixed as the slope varies. -/
theorem approximable_of_generation [CompactSpace X] [QuasiSeparatedSpace X]
    (j : E.Hom K) (hj : Injective (j η)) {hK : K.FP} (hg : ReflexiveGeneration hK T) :
    Approximable L₀⁻¹ := by
  apply Approximable.of_cofinal_twist (T := T ^ r)
  intro s
  obtain ⟨b, hb, hp, hd, hgen⟩ := hg (s+1) (Nat.succ_pos _)
  have he := eff_of_generated π hE hr j hj hK hp hd hgen
  refine ⟨s+1, Nat.le_succ _, approximable_of_qEff ⟨b, hb, ?_⟩⟩
  rw [mul_pow, pow_right_comm T r b, ← pow_mul _ (s+1) b, inv_pow, ← div_eq_mul_inv]
  exact he

end Effectivity

/-- The open-generation condition already used for the terminal kernel. -/
theorem approximable_of_powerSpans (π : X ⟶ Sp ℂ) [Smooth π] [IsProper π]
    [IsLocallyNoetherian X] (hE : E.FT) (hr : genericRank E = r)
    (j : E.Hom K) (hj : Injective (j η)) {hK : K.FP} (hg : PowerSpans hK T) :
    Approximable (detLine π hE hr)⁻¹ := by
  have := QuasiCompact.compactSpace_of_compactSpace π
  have := quasiSeparatedSpace_of_quasiSeparated π
  apply approximable_of_generation π hE hr j hj (hK := hK) (T := T)
  intro s hs
  obtain ⟨b, hb, h⟩ := hg s hs
  exact ⟨b, hb, symSheaf_fp (dual_fp hK) (s*b), dual_fp _, h.generic⟩

#print axioms saturation_le_ker
#print axioms iterate_saturation_of_torsionFree
#print axioms last_log_saturation_le_ker
#print axioms restrict_dual_surjective
#print axioms powerSpans_of_sym_generation
#print axioms dualPower_generated_of_injective
#print axioms powerSpans_of_injective
#print axioms weakDual_of_injective
#print axioms exists_rows
#print axioms eff_of_rectangle
#print axioms eff_of_generated
#print axioms approximable_of_generation
#print axioms approximable_of_powerSpans
end SatKernel
end Positive.Active.Deng

/-! ## The actual terminal kernel, image and saturated image on the sheet -/
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open Set CategoryTheory.Limits Bridge434.Cech
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active.SelectedFrame.Restriction.Twisted
open Deng Deng.TorsionDet Higgs OrderComparison Resolved PathGeneration.LocalSystem
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth
set_option maxHeartbeats 6500000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {Λ : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H Λ f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ}

variable (T : r.Twisted W D l) {U : ModSh.{0,0,0} T.B.Z.X.𝒪}
    (C : Grading (logCotangent T.B.Z.π T.B.boundary.divisor) U)
    (i : (T.B.μ.hom.lineMap D).toMod.Hom U) (hi : i ≠ 0)
    (hlen : (Chain.ofGrading C).p₀ ≤ l)
    (hb : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB)
local notation "R₁" => T.lastRank C i hi hlen hb
local notation "I₁" => T.lastImage C i hi hlen hb
local notation "A₁" => T.B.twist D l

local notation "L₁" => T.lastDet C i hi hlen hb
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C) i hi
local notation "θ₁" => Chain.θ (Chain.ofGrading C) k₁
local notation "K₁" => ModSh.Sub.mod (ModSh.Hom.ker θ₁)
open SatKernel
local notation "S₁" => T.lastSaturation C i hi hlen hb
local notation "D₁" => T.lastSatDet C i hi hlen hb
local notation "j₁" => T.lastInclusion C i hi hlen hb

/-- Before clearing the boundary, saturate the actual last log contractions
in the graded piece. This uses the vanishing of the next iterate. -/
theorem lastLogSaturation_le_ker (hb' : ((Chain.ofGrading C).piece (Chain.ofGrading C).p₀).VB) :
    saturation (sliceInclusion (power_vb (sncn_of_dim T.B.active_snc).logCot.vb k₁)
      ((Chain.ofGrading C).κ i k₁)) ≤ (θ₁).ker :=
  last_log_saturation_le_ker (sncn_of_dim T.B.active_snc) (Chain.ofGrading C) i
    ((Chain.ofGrading C).lastOrder_last i hi) (graded_piece_vb_all C hb' _)

/-- After clearing, the earlier saturation in the kernel is precisely
the saturation in the Hodge piece, pushed forward by the kernel inclusion. -/
theorem lastSaturation_ambient :
    ((θ₁).ker.subtype.comp (S₁).subtype).range = saturation ((θ₁).ker.subtype.comp j₁) :=
  saturation_in_ker θ₁ ((graded_piece_vb_all C hb _).tensor
    (sncn_of_dim T.B.active_snc).logCot.vb) j₁

theorem lastSaturation_le_ker : saturation ((θ₁).ker.subtype.comp j₁) ≤ (θ₁).ker := by
  rw [← T.lastSaturation_ambient C i hi hlen hb]
  refine ModSh.Sub.le_def.mpr fun x v hv ↦ ?_
  obtain ⟨w, rfl⟩ := hv
  exact ((S₁).subtype x w).property

/-- The same auxiliary line works for both the saturated and unsaturated images.
Only the terminal kernel supplies sections. Neither image has to be a bundle. -/
theorem lastPowerSpans_of_kernelSpans (hg : T.B.kernelSpans C hb k₁) :
    letI := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
    ∃ L : T.B.Z.X.Line, PowerSpans (T.lastSaturation_fp C i hi hlen hb) L ∧
      PowerSpans (T.lastImage_fp C i hi hlen hb) L := by
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  obtain ⟨L, hL⟩ := hg
  exact ⟨L, powerSpans_of_injective (T.lastSaturation_fp C i hi hlen hb) (S₁).subtype
      ((S₁).subtype_injective _) hL,
    powerSpans_of_injective (T.lastImage_fp C i hi hlen hb) j₁
      (T.lastInclusion_injective C i hi hlen hb _) hL⟩

/-- Generation is requested only at the determined terminal index. -/
theorem lastSatDet_inv_of_kernelSpans (hg : T.B.kernelSpans C hb k₁) :
    Approximable D₁⁻¹ := by
  have := T.B.proj
  have := IsProjective.isProper T.B.Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian T.B.Z.π
  obtain ⟨L, hL, _⟩ := T.lastPowerSpans_of_kernelSpans C i hi hlen hb hg
  exact approximable_of_powerSpans T.B.Z.π (T.lastSaturation_fp C i hi hlen hb).ft
    (T.lastSaturation_rank C i hi hlen hb) (.id _) (fun _ _ e ↦ e) hL

/-- Transport in the effective direction, without ignoring the possible
divisorial difference between the two determinants. -/
theorem lastDet_inv_of_kernelSpans (hg : T.B.kernelSpans C hb k₁) :
    Approximable L₁⁻¹ := by
  simpa only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel, one_mul] using
    (T.lastSatDet_inv_of_kernelSpans C i hi hlen hb hg).mul_eff
      (T.lastSatDet_div_lastDet C i hi hlen hb)

#print axioms lastLogSaturation_le_ker
#print axioms lastSaturation_ambient
#print axioms lastSaturation_le_ker
#print axioms lastPowerSpans_of_kernelSpans
#print axioms lastSatDet_inv_of_kernelSpans
#print axioms lastDet_inv_of_kernelSpans
end Positive.Active.SelectedFrame.Restriction.Twisted
end
