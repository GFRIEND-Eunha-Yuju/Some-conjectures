import ActivePositivity
import OAI.NumberTheory.Transcendence.Geo.ModSh.Sub
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Higgs contraction and determinants on the active boundary

All maps below are maps of module sheaves. The two factors of a tensor
product are only framed locally. The determinant of a change of such frames
is computed by a Kronecker product.
-/

open AlgebraicGeometry CategoryTheory Filter Module
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open scoped TensorProduct Topology Kronecker

namespace Positive.Active.Higgs
noncomputable section
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4800
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{0}} {E F G M : ModSh.{0, 0, 0} X.𝒪} {p q n r l : ℕ}

/-- Evaluate the second Hodge piece against a bundle of functionals. -/
def ks (θ : E.Hom (F.tensor M)) (ev : G.Pairing F X.𝒪.self) : (G.tensor E).Hom M :=
  M.tensorLid.toHom.comp ((ev.lift.tensor (.id M)).comp
    ((G.tensorAssoc F M).symm.toHom.comp ((ModSh.Hom.id G).tensor θ)))

/-- Stalk formula on an elementary tensor. -/
theorem ks_apply (θ : E.Hom (F.tensor M)) (ev : G.Pairing F X.𝒪.self)
    (x : X) (g : G x) (e : E x) (f : F x) (v : M x) (h : θ x e = f ⊗ₜ[X.𝒪 x] v) :
    ks θ ev x (g ⊗ₜ[X.𝒪 x] e) = ev x g f • v := by
  unfold ks
  simp only [ModSh.Hom.comp_stalk, LinearMap.comp_apply]
  rw [ModSh.Hom.tensor_tmul, h]
  rfl

private theorem basisNear (h : M.VBOfRank n) (x : X) :
    ∃ b : ∀ y : X, Basis (Fin n) (X.𝒪 y) (M y), ∀ i, M.RegAt x (fun y => b y i) := by
  classical
  obtain ⟨s, hs, he⟩ := ModSh.freeAt_iff_basis.mp (h x)
  let b (y : X) := if hy : ∃ b : Basis (Fin n) (X.𝒪 y) (M y), ∀ i, b i = s i y
    then hy.choose else (h.exists_os_basis y).some
  refine ⟨b, fun i => (hs i).congr ?_⟩
  filter_upwards [he] with y hy
  rw [show b y = hy.choose by unfold b; exact dite_eq_left hy]
  exact (hy.choose_spec i).symm

private theorem tensorChange {R U V : Type} [CommRing R] [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (a a' : Basis (Fin p) R U) (b b' : Basis (Fin q) R V) :
    ((a.tensorProduct b).reindex finProdFinEquiv).det
      ((a'.tensorProduct b').reindex finProdFinEquiv) = (a.det a') ^ q * (b.det b') ^ p := by
  rw [Basis.det_reindex]
  have he : ((a'.tensorProduct b').reindex finProdFinEquiv) ∘ finProdFinEquiv =
      ⇑(a'.tensorProduct b') := by ext i; simp
  rw [he, Basis.det_apply, Basis.det_apply, Basis.det_apply]
  have hm : (a.tensorProduct b).toMatrix (a'.tensorProduct b') =
      a.toMatrix a' ⊗ₖ b.toMatrix b' := by
    ext ⟨i,j⟩ ⟨k,m⟩
    simp only [Basis.toMatrix_apply, Basis.tensorProduct_apply,
      Basis.tensorProduct_repr_tmul_apply, Matrix.kroneckerMap_apply]
    exact mul_comm _ _
  rw [hm, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin]

private def vol (h : M.VBOfRank n) (b : ∀ y : X, Basis (Fin n) (X.𝒪 y) (M y)) :
    X.Rawˣ :=
  (show IsUnit (fun y : X => h.volume y (b y) : X.Raw) from
    Pi.isUnit_iff.mpr fun y => h.isUnit_volume_basis (b y)).unit

private def tensorBasis (a : ∀ y : X, Basis (Fin p) (X.𝒪 y) (E y))
    (b : ∀ y : X, Basis (Fin q) (X.𝒪 y) (F y)) (y : X) :
    Basis (Fin (p*q)) (X.𝒪 y) ((E.tensor F) y) :=
  ((a y).tensorProduct (b y)).reindex finProdFinEquiv

private theorem vol_ratio (hE : E.VBOfRank p) (hF : F.VBOfRank q)
    (a a' : ∀ y : X, Basis (Fin p) (X.𝒪 y) (E y))
    (b b' : ∀ y : X, Basis (Fin q) (X.𝒪 y) (F y)) :
    vol (hE.tensor hF) (tensorBasis a b) / (vol hE a ^ q * vol hF b ^ p) =
      vol (hE.tensor hF) (tensorBasis a' b') / (vol hE a' ^ q * vol hF b' ^ p) := by
  rw [div_eq_div_iff_mul_eq_mul]
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val]
  funext y
  simp only [Pi.mul_apply, Pi.pow_apply, vol, IsUnit.unit_spec]
  have hd : (tensorBasis a b y).det (tensorBasis a' b' y) =
      ((a y).det (a' y)) ^ q * ((b y).det (b' y)) ^ p :=
    tensorChange (a y) (a' y) (b y) (b' y)
  have ht := ((hE.tensor hF).volume_basis (tensorBasis a b y) (tensorBasis a' b' y)).trans
    (congrArg (fun d => (hE.tensor hF).volume y (tensorBasis a b y) * d) hd)
  rw [hE.volume_basis (a y) (a' y), hF.volume_basis (b y) (b' y), ht, mul_pow, mul_pow]
  have mul_id (w e f a b : X.Os y) : w * ((e*a) * (f*b)) = w * (a*b) * (e*f) := by ac_rfl
  exact mul_id _ _ _ _ _

/-- The determinant formula holds for arbitrary locally free sheaves. -/
theorem detLine_tensor (hE : E.VBOfRank p) (hF : F.VBOfRank q) :
    (E.tensor F).detLine.Isomorphic (E.detLine ^ q * F.detLine ^ p) := by
  apply LineBundle.Isomorphic.symm
  let a := fun y : X => (hE.exists_os_basis y).some
  let b := fun y : X => (hF.exists_os_basis y).some
  refine ⟨vol (hE.tensor hF) (tensorBasis a b) / (vol hE a ^ q * vol hF b ^ p),
    LineBundle.principal_mul_eq_iff.mpr (fun x => ?_)⟩
  obtain ⟨a', ha⟩ := basisNear hE x
  obtain ⟨b', hb⟩ := basisNear hF x
  have ht : ∀ i, (E.tensor F).RegAt x (fun y => tensorBasis a' b' y i) := by
    intro i
    obtain ⟨⟨j,k⟩, rfl⟩ := (finProdFinEquiv : Fin p × Fin q ≃ Fin (p * q)).surjective i
    simp only [tensorBasis, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.tensorProduct_apply]
    exact ModSh.regAt_tmul (ha j) (hb k)
  have hu : (E.detLine ^ q * F.detLine ^ p).RegAt x (vol hE a' ^ q * vol hF b' ^ p).val := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
    exact ((hE.regAt_volume ha).pow q).mul ((hF.regAt_volume hb).pow p)
  rw [vol_ratio hE hF a a' b b', div_eq_mul_inv, div_eq_mul_inv, Units.val_mul]
  exact ((hE.tensor hF).regAt_volume ht).mul hu.inv

/-- Exactness for the actual kernel and image. No globally chosen right inverse. -/
theorem detLine_image (u : E.Hom M) (hE : E.VBOfRank p)
    (hK : u.ker.mod.VBOfRank r) (hI : u.range.mod.VBOfRank n) (hr : r + n = p) :
    E.detLine.Isomorphic (u.ker.mod.detLine * u.range.mod.detLine) := by
  let v := u.codRestrict u.range (fun x e => ⟨e, rfl⟩)
  refine ModSh.detLine_exact u.ker.subtype v u.ker.subtype_injective ?_ ?_ hK hE hI hr
  · intro x e
    constructor
    · intro he
      exact ⟨⟨e, congrArg Subtype.val he⟩, rfl⟩
    · rintro ⟨z,rfl⟩
      exact Subtype.ext z.property
  · rintro x ⟨_,e,rfl⟩
    exact ⟨e,rfl⟩

variable [IsIntegral X] {H A B : X.Line}

/-- The induced map on top wedges is effective even when the rank drops on fibres. -/
theorem eff_det (u : E.Hom M) (hE : E.VBOfRank n) (hM : M.VBOfRank n)
    {x : X} (hi : Function.Injective (u x)) : Eff (M.detLine / E.detLine) := by
  let v : E.Hom (M.twist 1) :=
    ⟨u.stalk, Sheets.map_of_regAt fun _ _ hv => ModSh.twist_one_regAt.mpr (u.regAt hv)⟩
  simpa using LogDifferential.eff_det_of_injective hE hM v (x := x) hi

/-- Transfer across an effective determinant comparison. -/
theorem transfer (h : Eff (B / A)) (ha : Approximable (A ^ l / H)) :
    Approximable (B ^ l / H) := by
  have ht := ha.mul_eff (h.pow l)
  rwa [div_pow, mul_comm, div_mul_div_cancel] at ht

/-- Independent perturbations can be combined, with a common exponent. -/
theorem approx_mul (ha : Approximable A) (hb : Approximable B) : Approximable (A * B) := by
  intro C hc s
  refine ⟨2, by decide, ?_⟩
  rw [mul_pow, mul_pow, ← mul_assoc, ← pow_mul, ← pow_mul]
  exact (hb.big_mul_pow (ha.big_mul_pow hc _) _).qEff

omit [IsIntegral X] in
theorem approx_pow (ha : Approximable A) (m : ℕ) : Approximable (A ^ m) := by
  intro C hc s
  simpa only [pow_mul] using ha C hc (m * s)

variable {k : Type} [Field k] {π : X ⟶ Sp k} {D : Set X}

/-- The contraction can have a kernel. Its image is used as a bundle of full
rank inside the logarithmic cotangent bundle, without a splitting. -/
theorem eff_ks (h : SNCN π D n) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    (hK : (ks θ ev).ker.mod.VBOfRank r) (hI : (ks θ ev).range.mod.VBOfRank n)
    (hr : r + n = q * p) :
    Eff (logCanonical π D / ((G.detLine ^ p * E.detLine ^ q) / (ks θ ev).ker.mod.detLine)) := by
  let u := ks θ ev
  have ht := (detLine_tensor hG hE).symm.trans (detLine_image u (hG.tensor hE) hK hI hr)
  have he := ht.mul (.refl (u.ker.mod.detLine)⁻¹)
  rw [mul_comm u.ker.mod.detLine, mul_assoc u.range.mod.detLine, mul_inv_cancel, mul_one] at he
  rw [div_eq_mul_inv, div_eq_mul_inv, (h.logCanonical_iso.mul he.inv).eff_iff]
  exact eff_det u.range.subtype hI h.logCot (u.range.subtype_injective (genericPoint X))

/-- Rectangular Kodaira-Spencer criterion. Positivity is checked separately
on the Hodge pieces and the inverse determinant of the kernel. -/
theorem approximable_ks (h : SNCN π D n) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    (hK : (ks θ ev).ker.mod.VBOfRank r) (hI : (ks θ ev).range.mod.VBOfRank n)
    (hr : r + n = q * p)
    (hsource : Approximable ((G.detLine ^ p * E.detLine ^ q) ^ l / H))
    (hker : Approximable (ks θ ev).ker.mod.detLine⁻¹) :
    Approximable (logCanonical π D ^ l / H) := by
  apply transfer (eff_ks h hG hE θ ev hK hI hr)
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, mul_right_comm]
  exact approx_mul hsource (approx_pow hker l)

/-- When the contraction is square, injectivity at just one stalk is enough.
Neither the kernel nor the image has to be provided as a vector bundle. -/
theorem eff_ks_injective (h : SNCN π D (q*p)) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    {x : X} (hi : Function.Injective (ks θ ev x)) :
    Eff (logCanonical π D / (G.detLine ^ p * E.detLine ^ q)) := by
  rw [div_eq_mul_inv, (h.logCanonical_iso.mul (detLine_tensor hG hE).symm.inv).eff_iff]
  exact eff_det (ks θ ev) (hG.tensor hE) h.logCot hi

theorem approximable_ks_injective (h : SNCN π D (q*p)) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    {x : X} (hi : Function.Injective (ks θ ev x))
    (ha : Approximable ((G.detLine ^ p * E.detLine ^ q) ^ l / H)) :
    Approximable (logCanonical π D ^ l / H) :=
  transfer (eff_ks_injective h hG hE θ ev hi) ha

/-- The other full-rank situation concerns the Higgs map itself. Here the
rank of the second Hodge piece is the exponent of the log canonical line. -/
theorem eff_higgs (h : SNCN π D n) (hF : F.VBOfRank q) (hE : E.VBOfRank (q*n))
    (θ : E.Hom (F.tensor (logCotangent π D))) {x : X} (hi : Function.Injective (θ x)) :
    Eff (logCanonical π D ^ q / (E.detLine / F.detLine ^ n)) := by
  have he := (LineBundle.Isomorphic.refl (F.detLine ^ n)).mul (h.logCanonical_iso.pow q)
  have ht := he.trans (detLine_tensor hF h.logCot).symm
  rw [div_div_eq_mul_div, mul_comm, div_eq_mul_inv, (ht.mul (.refl _)).eff_iff]
  exact eff_det θ hE (hF.tensor h.logCot) hi

/-- Positivity of the graded determinants separately gives the required
approximation. No assumption that the graded bundles split into lines. -/
theorem approximable_higgs (h : SNCN π D n) (hF : F.VBOfRank q) (hE : E.VBOfRank (q*n))
    (θ : E.Hom (F.tensor (logCotangent π D))) {x : X} (hi : Function.Injective (θ x))
    (ha : Approximable (E.detLine / H)) (hb : Approximable F.detLine⁻¹) :
    Approximable (logCanonical π D ^ q / H) := by
  have hs : Approximable (E.detLine / F.detLine ^ n / H) := by
    rw [div_right_comm, div_eq_mul_inv _ (F.detLine ^ n), ← inv_pow]
    exact approx_mul ha (approx_pow hb n)
  have hp := hs.mul_eff (eff_higgs h hF hE θ hi)
  rwa [mul_comm, div_mul_div_cancel] at hp

/-! ## Symmetric contractions

For symmetric Kodaira-Spencer maps we can account for the alternating
relations by augmenting with the exterior product. This gives a comparison
without requiring any extension of the generic kernel as a subbundle.
-/

omit [IsIntegral X] in
theorem detLine_prod (hM : M.VBOfRank n) (hE : E.VBOfRank p) :
    (M.prod E).detLine.Isomorphic (M.detLine * E.detLine) := by
  refine ModSh.detLine_exact (M.inl E) (M.snd E) ?_ ?_ ?_ hM (hM.prod hE) hE rfl
  · exact fun _ _ _ he => congrArg Prod.fst he
  · intro x z
    constructor
    · intro hz
      exact ⟨z.1, Prod.ext rfl (show z.2 = 0 from hz).symm⟩
    · rintro ⟨_,rfl⟩
      rfl
  · exact fun _ y => ⟨(0,y),rfl⟩

/-- The canonical exterior multiplication on two copies of a bundle. -/
def alt (E : ModSh.{0, 0, 0} X.𝒪) : (E.tensor E).Hom (E.exterior 2) :=
  ((E.wedgeLeft 1).precomp (.id E) E.exteriorOne.symm.toHom).lift

omit [IsIntegral X] in
theorem alt_apply (x : X) (v : Fin 2 → E x) :
    alt E x (v 0 ⊗ₜ[X.𝒪 x] v 1) = Wedge.wedge (X.𝒪 x) 2 v := by
  change Wedge.mul (Nat.add_comm 1 1) ((Wedge.oneEquiv (X.𝒪 x) _).symm (v 0))
    ((Wedge.oneEquiv (X.𝒪 x) _).symm (v 1)) = _
  have he : (fun _ : Fin 1 => v 1) = v ∘ Fin.succ := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  rw [Wedge.wedge_succ (n := 1) v, Wedge.oneEquiv_symm_apply (v 1), he]

omit [IsIntegral X] in
private theorem square_injective (u : E.Hom M) (hE : E.VBOfRank n)
    (hM : M.VBOfRank n) {x : X} (hs : Function.Surjective (u x)) :
    Function.Injective (u x) := by
  obtain ⟨b⟩ := hE.exists_basis x
  obtain ⟨c⟩ := hM.exists_basis x
  let := Module.Finite.of_basis c
  let e := b.equiv c (Equiv.refl _)
  exact OrzechProperty.injective_of_surjective_of_injective e.toLinearMap (u x) e.injective hs

omit [IsIntegral X] in
/-- The alternating summand is covered by differences of tensors in the
kernel of any symmetric contraction when two is invertible at the test stalk. -/
theorem surjective_prod_alt (u : (E.tensor E).Hom M) {x : X}
    (h₂ : IsUnit (2 : X.𝒪 x)) (hs : Function.Surjective (u x))
    (hsym : ∀ a b : E x, u x (a ⊗ₜ[X.𝒪 x] b) = u x (b ⊗ₜ[X.𝒪 x] a)) :
    Function.Surjective (u.prod (alt E) x) := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv'.mp h₂
  have hker (w : Wedge (X.𝒪 x) 2 (E x)) :
      ∃ z : (E.tensor E) x, u x z = 0 ∧ alt E x z = w := by
    induction w using Wedge.induction with
    | zero => exact ⟨0, map_zero _, map_zero _⟩
    | add _ _ h₁ h₂ =>
      obtain ⟨a,ha,ha'⟩ := h₁
      obtain ⟨b,hb,hb'⟩ := h₂
      exact ⟨a + b, by rw [map_add, ha, hb, add_zero], by rw [map_add, ha', hb']⟩
    | smul c _ h =>
      obtain ⟨a,ha,ha'⟩ := h
      exact ⟨c • a, by rw [map_smul, ha, smul_zero], by rw [map_smul, ha']⟩
    | ι v =>
      have hv : alt E x (v 1 ⊗ₜ[X.𝒪 x] v 0) = -Wedge.wedge (X.𝒪 x) 2 v := by
        have he := (alt_apply (E := E) x (v ∘ Equiv.swap 0 1)).trans
          ((Wedge.wedge (X.𝒪 x) 2).map_swap v (show (0 : Fin 2) ≠ 1 by decide))
        simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right] using he
      refine ⟨d • (v 0 ⊗ₜ[X.𝒪 x] v 1 - v 1 ⊗ₜ[X.𝒪 x] v 0), ?_, ?_⟩
      · rw [map_smul, map_sub, hsym, sub_self, smul_zero]
      · rw [map_smul, map_sub, alt_apply x v, hv, sub_neg_eq_add,
          ← two_smul (X.𝒪 x), smul_smul, hd, one_smul]
  rintro ⟨m,w⟩
  obtain ⟨a,ha⟩ := hs m
  obtain ⟨b,hb,hb'⟩ := hker (w - alt E x a)
  exact ⟨b + a, Prod.ext (show u x (b + a) = m by rw [map_add, hb, zero_add, ha])
    (show alt E x (b + a) = w by rw [map_add, hb', sub_add_cancel])⟩

/-- Determinant comparison in the full symmetric dimension. The only rank
condition on the map is surjectivity at a single stalk, e.g. the generic one. -/
theorem eff_ks_symmetric (h : SNCN π D n) (hE : E.VBOfRank p)
    (hr : n + p.choose 2 = p * p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    {x : X} (h₂ : IsUnit (2 : X.𝒪 x)) (hs : Function.Surjective (ks θ ev x))
    (hsym : ∀ a b : E x, ks θ ev x (a ⊗ₜ[X.𝒪 x] b) = ks θ ev x (b ⊗ₜ[X.𝒪 x] a)) :
    Eff (logCanonical π D / (E.detLine ^ (p+p) / (E.exterior 2).detLine)) := by
  let w := (ks θ ev).prod (alt E)
  have hw : ((logCotangent π D).prod (E.exterior 2)).VBOfRank (p*p) :=
    hr ▸ (h.logCot.prod (hE.exterior 2))
  have hi := square_injective w (hE.tensor hE) hw (surjective_prod_alt _ h₂ hs hsym)
  have he := (h.logCanonical_iso.mul (.refl (E.exterior 2).detLine)).trans
    (detLine_prod h.logCot (hE.exterior 2)).symm
  rw [div_div_eq_mul_div, pow_add, div_eq_mul_inv,
    (he.mul (detLine_tensor hE hE).symm.inv).eff_iff]
  exact eff_det w (hE.tensor hE) hw hi

/-- For rank two on a threefold the alternating summand is exactly the
Hodge determinant. Cancelling it gives the third power, with no positivity
condition on either Hodge piece or on a kernel. -/
theorem eff_ks_symmetric_two (h : SNCN π D 3) (hE : E.VBOfRank 2)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    {x : X} (h₂ : IsUnit (2 : X.𝒪 x)) (hs : Function.Surjective (ks θ ev x))
    (hsym : ∀ a b : E x, ks θ ev x (a ⊗ₜ[X.𝒪 x] b) = ks θ ev x (b ⊗ₜ[X.𝒪 x] a)) :
    Eff (logCanonical π D / E.detLine ^ 3) := by
  have he := eff_ks_symmetric h hE rfl θ ev h₂ hs hsym
  have e : (E.exterior 2).detLine.Isomorphic E.detLine :=
    LineBundle.isomorphic_iff_equiv.mpr ⟨hE.exterior_top.detEquiv.symm.trans
      ((E.exterior 2).exteriorOne.trans hE.detEquiv)⟩
  rw [div_div_eq_mul_div, div_eq_mul_inv,
    (((LineBundle.Isomorphic.refl _).mul e).mul (.refl _)).eff_iff,
    ← div_eq_mul_inv, show 2 + 2 = 3 + 1 from rfl, pow_succ, mul_div_mul_right_eq_div] at he
  exact he

theorem approximable_ks_symmetric_two (h : SNCN π D 3) (hE : E.VBOfRank 2)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    {x : X} (h₂ : IsUnit (2 : X.𝒪 x)) (hs : Function.Surjective (ks θ ev x))
    (hsym : ∀ a b : E x, ks θ ev x (a ⊗ₜ[X.𝒪 x] b) = ks θ ev x (b ⊗ₜ[X.𝒪 x] a))
    (ha : Approximable (E.detLine ^ (3*l) / H)) :
    Approximable (logCanonical π D ^ l / H) := by
  rw [pow_mul] at ha
  exact transfer (eff_ks_symmetric_two h hE θ ev h₂ hs hsym) ha

/-! ## Infinitesimal criterion at the generic point -/

/-- Evaluate the Higgs field in a tangent direction, viewed as a functional
on the cotangent module. This construction is independent of the pairing. -/
def tangent (θ : E.Hom (F.tensor M)) (x : X) (d : Module.Dual (X.𝒪 x) (M x)) :
    E x →ₗ[X.𝒪 x] F x :=
  (TensorProduct.rid (X.𝒪 x) (F x)).toLinearMap.comp ((d.lTensor (F x)).comp (θ x))

omit [IsIntegral X] in
/-- Compatibility of tangent and cotangent contraction for arbitrary tensors. -/
theorem eval_ks (θ : E.Hom (F.tensor M)) (ev : G.Pairing F X.𝒪.self) (x : X)
    (d : Module.Dual (X.𝒪 x) (M x)) (g : G x) (e : E x) :
    d (ks θ ev x (g ⊗ₜ[X.𝒪 x] e)) = ev x g (tangent θ x d e) := by
  unfold ks tangent
  simp only [ModSh.Hom.comp_stalk, LinearMap.comp_apply]
  rw [ModSh.Hom.tensor_tmul]
  generalize θ x e = t
  change F x ⊗[X.𝒪 x] M x at t
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]
  | tmul f m =>
    change d (ev x g f • m) = ev x g (d m • f)
    rw [map_smul, map_smul]
    exact mul_comm _ _

local notation "η" => genericPoint X

/-- Infinitesimal injectivity on the generic logarithmic tangent space yields
full rank of the contraction. Only separation in the second argument is used. -/
theorem surjective_ks_of_tangent (θ : E.Hom (F.tensor M)) (ev : G.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : G η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η)) : Function.Surjective (ks θ ev η) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  apply LinearMap.dualMap_injective_iff.mp
  intro d d' he
  apply hi
  apply LinearMap.ext
  intro e
  apply hsep
  intro g
  rw [← eval_ks, ← eval_ks]
  exact DFunLike.congr_fun he (g ⊗ₜ[X.𝒪 η] e)

/-- Symmetry can likewise be tested on the infinitesimal Higgs operators. -/
theorem symmetric_ks_of_tangent (θ : E.Hom (F.tensor M)) (ev : E.Pairing F X.𝒪.self)
    (hsym : ∀ d (a b : E η), ev η a (tangent θ η d b) = ev η b (tangent θ η d a))
    (a b : E η) : ks θ ev η (a ⊗ₜ[X.𝒪 η] b) = ks θ ev η (b ⊗ₜ[X.𝒪 η] a) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  apply Module.eval_apply_injective (X.𝒪 η)
  apply LinearMap.ext
  intro d
  exact (eval_ks θ ev η d a b).trans ((hsym d a b).trans (eval_ks θ ev η d b a).symm)

/-- Full dimension of the target space of operators. Injectivity of the
infinitesimal period map gives an effective comparison of determinants. -/
theorem eff_of_tangent (h : SNCN π D (q*p)) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : G η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η)) :
    Eff (logCanonical π D / (G.detLine ^ p * E.detLine ^ q)) := by
  have hs := surjective_ks_of_tangent θ ev hsep hi
  exact eff_ks_injective h hG hE θ ev (square_injective _ (hG.tensor hE) h.logCot hs)

/-- Rank-two symmetric variation in dimension three, using the tangent
operators alone for the rank and symmetry tests. -/
theorem eff_of_symmetric_tangent_two [NeZero (2 : k)] (h : SNCN π D 3) (hE : E.VBOfRank 2)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : E η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η))
    (hsym : ∀ d (a b : E η), ev η a (tangent θ η d b) = ev η b (tangent θ η d a)) :
    Eff (logCanonical π D / E.detLine ^ 3) := by
  have h₂ : IsUnit (2 : X.Fn) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : k))).map π.spFn
  exact eff_ks_symmetric_two h hE θ ev h₂ (surjective_ks_of_tangent θ ev hsep hi)
    (symmetric_ks_of_tangent θ ev hsym)

/-- A direct input to active positivity with the Hodge line itself as the
denominator. Its rational effectivity suffices, in particular bigness suffices. -/
theorem approximable_of_symmetric_tangent_two [NeZero (2 : k)] (h : SNCN π D 3)
    (hE : E.VBOfRank 2) (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : E η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η))
    (hsym : ∀ d (a b : E η), ev η a (tangent θ η d b) = ev η b (tangent θ η d a))
    (ha : Approximable E.detLine) (hl : 0 < l) :
    Approximable (logCanonical π D ^ l / E.detLine) := by
  apply transfer (eff_of_symmetric_tangent_two h hE θ ev hsep hi hsym)
  rw [← pow_mul, show 3 * l = (3 * l - 1) + 1 by omega, pow_succ, mul_div_cancel_right]
  exact approx_pow ha _

/-- Allow a comparison with any Hodge weights up to the two determinant
exponents. The map from `H` only involves the two graded pieces. -/
theorem approximable_of_tangent (h : SNCN π D (q*p)) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : G η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η))
    (hg : Approximable G.detLine) (he : Approximable E.detLine)
    {a b : ℕ} (ha : a ≤ p*l) (hb : b ≤ q*l)
    (φ : H.toMod.Hom (G.detLine ^ a * E.detLine ^ b).toMod) (hne : φ ≠ 0) :
    Approximable (logCanonical π D ^ l / H) := by
  apply transfer (eff_of_tangent h hG hE θ ev hsep hi)
  have hp := (approx_mul (approx_pow hg (p*l-a)) (approx_pow he (q*l-b))).mul_eff
    (LogDifferential.eff_of_hom φ hne)
  rw [← mul_div_assoc, mul_mul_mul_comm, ← pow_add, ← pow_add, Nat.sub_add_cancel ha,
    Nat.sub_add_cancel hb, pow_mul, pow_mul, ← mul_pow] at hp
  exact hp

/-- In arbitrary symmetric rank the natural denominator is the determinant
of the tensor square divided by that of the alternating square. This needs
no positivity assumption on any of the graded pieces. -/
theorem approximable_of_symmetric_tangent [NeZero (2 : k)] (h : SNCN π D n) (hE : E.VBOfRank p)
    (hr : n + p.choose 2 = p * p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : E.Pairing F X.𝒪.self)
    (hsep : ∀ a b : F η, (∀ g : E η, ev η g a = ev η g b) → a = b)
    (hi : Function.Injective (tangent θ η))
    (hsym : ∀ d (a b : E η), ev η a (tangent θ η d b) = ev η b (tangent θ η d a)) (l : ℕ) :
    Approximable (logCanonical π D ^ l /
      (E.detLine ^ (p+p) / (E.exterior 2).detLine) ^ l) := by
  have h₂ : IsUnit (2 : X.Fn) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : k))).map π.spFn
  have he := eff_ks_symmetric h hE hr θ ev h₂ (surjective_ks_of_tangent θ ev hsep hi)
    (symmetric_ks_of_tangent θ ev hsym)
  rw [← div_pow]
  exact approximable_of_qEff (he.pow l).qEff

#print axioms ks
#print axioms ks_apply
#print axioms detLine_tensor
#print axioms detLine_image
#print axioms eff_det
#print axioms transfer
#print axioms approx_mul
#print axioms approx_pow
#print axioms eff_ks
#print axioms approximable_ks
#print axioms eff_ks_injective
#print axioms approximable_ks_injective
#print axioms eff_higgs
#print axioms approximable_higgs
#print axioms detLine_prod
#print axioms alt
#print axioms alt_apply
#print axioms surjective_prod_alt
#print axioms eff_ks_symmetric
#print axioms eff_ks_symmetric_two
#print axioms approximable_ks_symmetric_two
#print axioms tangent
#print axioms eval_ks
#print axioms surjective_ks_of_tangent
#print axioms symmetric_ks_of_tangent
#print axioms eff_of_tangent
#print axioms eff_of_symmetric_tangent_two
#print axioms approximable_of_symmetric_tangent_two
#print axioms approximable_of_tangent
#print axioms approximable_of_symmetric_tangent

end
end Positive.Active.Higgs
