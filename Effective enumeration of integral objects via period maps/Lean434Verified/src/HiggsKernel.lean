import HiggsCriterion
import OAI.NumberTheory.Transcendence.Geo.Log.Pole
import OAI.NumberTheory.Vojta.Geometry.Birational.Hartogs

/-! # Determinants of generically surjective maps with singular kernel

Use actual multilinear forms on the exterior power of the kernel. Only the
source and the target must be bundles. At each DVR a basis can be chosen
with sufficiently many initial vectors in the kernel, even over the locus
where the map on residue fields loses rank. The generic determinant then
has no poles and extends by normality.
-/

open AlgebraicGeometry CategoryTheory Module Filter Topology
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume

namespace Positive.Active.Higgs
noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 4800
set_option synthInstance.maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

variable {p q r n d l : ℕ}

/-- Over a PID the image is free, so the kernel is a direct summand. We
need only a lower bound for the number of vectors in the kernel. -/
private theorem adapted {R V W : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (f : V →ₗ[R] W) (v : Basis (Fin (r+n)) R V) (w : Basis (Fin n) R W) :
    ∃ (a : Fin r → LinearMap.ker f) (b : Fin n → V) (c : Basis (Fin (r+n)) R V),
      ⇑c = Fin.append ((LinearMap.ker f).subtype ∘ a) b := by
  let := Module.Free.of_basis v
  let := Module.Finite.of_basis v
  let := Module.Free.of_basis w
  let := Module.Finite.of_basis w
  have hs : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  have he : Function.Exact (LinearMap.ker f).subtype f.rangeRestrict := by
    intro x
    exact ⟨fun h => ⟨⟨x,congrArg Subtype.val h⟩,rfl⟩, by
      rintro ⟨z,rfl⟩
      exact Subtype.ext z.property⟩
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  obtain ⟨e,he₁,_⟩ := he.splitSurjectiveEquiv (LinearMap.ker f).subtype_injective ⟨s,hs⟩
  let k := finrank R (LinearMap.ker f)
  let m := finrank R (LinearMap.range f)
  have hkm : k + m = r + n := by
    rw [← show finrank R V = r+n by simpa using finrank_eq_card_basis v, e.finrank_eq]
    exact (finrank_prod (R := R) (M := LinearMap.ker f) (M' := LinearMap.range f)).symm
  have hm : m ≤ n := (LinearMap.range f).finrank_le.trans_eq
    (by simpa using finrank_eq_card_basis w)
  let a := finBasis R (LinearMap.ker f)
  let b := finBasis R (LinearMap.range f)
  let j : Fin k ⊕ Fin m ≃ Fin (r+n) := finSumFinEquiv.trans (finCongr hkm)
  let c := ((a.prod b).map e.symm).reindex j
  let i (z : Fin r) : Fin k := ⟨z,by omega⟩
  refine ⟨a ∘ i,fun z => c (z.natAdd r),c,?_⟩
  have hc (z : Fin r) : c (z.castAdd n) = (LinearMap.ker f).subtype (a (i z)) := by
    have hj : j.symm (z.castAdd n) = Sum.inl (i z) := j.symm_apply_eq.mpr (Fin.ext rfl)
    unfold c
    rw [Basis.reindex_apply, hj, he₁, Basis.map_apply]
    simp
  exact (Fin.append_castAdd_natAdd (m := r) (n := n) (f := c)).symm.trans
    (congrArg (fun t => Fin.append t (fun z => c (z.natAdd r))) (funext hc))

variable {X : Scheme.{0}} [IsIntegral X] {E M K : ModSh.{0,0,0} X.𝒪} {T H : X.Line}
local notation "η" => genericPoint X

/-- A `T`-valued multilinear form on `d` copies of the actual top exterior
power. No determinant line of a possibly singular sheaf is used. -/
abbrev KernelForm (K : ModSh.{0,0,0} X.𝒪) (r d : ℕ) (T : X.Line) :=
  ModSh.Multi (fun _ : Fin d => K.exterior r) T.toMod

/-- The scalar obtained by dividing two volumes is independent of the adapted
frame. The identity holds also on dependent tuples, without any division. -/
private theorem coefficient {R V W : Type} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] (f : V →ₗ[R] W) (hs : Function.Surjective f)
    (v : Basis (Fin (r+n)) R V) (w : Basis (Fin n) R W)
    (α : V [⋀^Fin (r+n)]→ₗ[R] R) (β : W [⋀^Fin n]→ₗ[R] R)
    (ha : ∀ b : Basis (Fin (r+n)) R V, IsUnit (α b)) (hb : IsUnit (β w))
    (φ : MultilinearMap R (fun _ : Fin d => Wedge R r (LinearMap.ker f)) R)
    (hne : φ ≠ 0) :
    ∃ c : R, c ≠ 0 ∧ ∀ (x : Fin r → LinearMap.ker f) (y : Fin n → V),
      φ (fun _ => Wedge.wedge R r x) * β (f ∘ y) ^ d =
      c * α (Fin.append ((LinearMap.ker f).subtype ∘ x) y) ^ d := by
  let := Module.Finite.of_basis v
  have hr : finrank R (LinearMap.ker f) = r := by
    have e := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_eq_card_basis w,
      finrank_eq_card_basis v, Fintype.card_fin, Fintype.card_fin] at e
    omega
  let a := Module.finBasisOfFinrankEq R (LinearMap.ker f) hr
  obtain ⟨b,hb'⟩ := Wedge.exists_det_basis _ f (LinearMap.ker f).subtype_injective
    f.exact_subtype_ker_map hs a w
  let z := Wedge.wedge R r a
  have scale (t : Fin d → Wedge R r (LinearMap.ker f)) :
      φ t = (∏ i, Wedge.volume a (t i)) * φ (fun _ => z) := by
    have e := φ.map_smul_univ (fun i => Wedge.volume a (t i)) (fun _ => z)
    simpa only [z, Wedge.volume_smul, smul_eq_mul] using e
  have hn : φ (fun _ => z) ≠ 0 := by
    intro hz
    apply hne
    ext t
    rw [scale, hz, mul_zero]
    rfl
  refine ⟨φ (fun _ => z) * β w ^ d / α b ^ d,
    div_ne_zero (mul_ne_zero hn (pow_ne_zero _ hb.ne_zero)) (pow_ne_zero _ (ha b).ne_zero), ?_⟩
  intro x y
  have va (t : Fin (r+n) → V) : α t = α b * b.det t :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b α) t
  have vb (t : Fin n → W) : β t = β w * w.det t :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det w β) t
  rw [scale, va (Fin.append _ y), vb (f ∘ y), hb', mul_pow (α b), ← mul_assoc _ (α b ^ d),
    div_mul_cancel₀ _ (pow_ne_zero _ (ha b).ne_zero)]
  simp only [Wedge.volume_wedge, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow]
  ac_rfl

private theorem generic_coefficient (u : E.Hom M) (hE : E.VBOfRank (r+n)) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) (φ : KernelForm u.ker.mod r d T) (hne : φ η ≠ 0) :
    ∃ c : X.Os η, c ≠ 0 ∧ ∀ (x : Fin r → u.ker.mod η) (y : Fin n → E η),
      (show X.Os η from φ η (fun _ => Wedge.wedge (X.Os η) r x)) * hM.volume η (u η ∘ y) ^ d =
      c * hE.volume η (Fin.append (u.ker.subtype η ∘ x) y) ^ d := by
  let : Field (X.Os η) := X.fieldGeneric
  obtain ⟨w⟩ := hM.exists_os_basis η
  exact coefficient (u η) hs (hE.exists_os_basis η).some w (hE.volume η) (hM.volume η)
    (fun b => hE.isUnit_volume_basis b) (hM.isUnit_volume_basis w) (φ η) hne

/-- Clear the denominator at a DVR by using an adapted basis of the source.
No basis of the image is used away from this one stalk. -/
private theorem regular_coefficient (u : E.Hom M) (hE : E.VBOfRank (r+n)) (hM : M.VBOfRank n)
    (φ : KernelForm u.ker.mod r d T) {c : X.Os η}
    (hc : ∀ (x : Fin r → u.ker.mod η) (y : Fin n → E η),
      (show X.Os η from φ η (fun _ => Wedge.wedge (X.Os η) r x)) * hM.volume η (u η ∘ y) ^ d =
      c * hE.volume η (Fin.append (u.ker.subtype η ∘ x) y) ^ d)
    (x : X) (hx : IsDiscreteValuationRing (X.Os x)) :
    ∃ s : X.Raw, (T * (M.detLine / E.detLine) ^ d).RegAt x s ∧ s η = c := by
  obtain ⟨a,b,B,hB⟩ := adapted (R := X.Os x) (u x) (hE.exists_os_basis x).some (hM.exists_os_basis x).some
  choose v hv ev using fun i => u.ker.mod.exists_regAt (a i)
  choose w hw ew using fun i => E.exists_regAt (b i)
  let t : Fin (r+n) → E.Raw := Fin.append (fun i y => u.ker.subtype y (v i y)) w
  have ht (i) : E.RegAt x (t i) := by
    induction i using Fin.addCases with
    | left i => unfold t; rw [Fin.append_left]; exact u.ker.subtype.regAt (hv i)
    | right i => unfold t; rw [Fin.append_right]; exact hw i
  have et (y : X) : (fun i => t i y) =
      Fin.append (u.ker.subtype y ∘ fun i => v i y) (fun i => w i y) := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [t, Fin.append_left, Function.comp_apply]
    | right i => simp only [t, Fin.append_right]
  have hu : IsUnit (hE.volume x (fun i => t i x)) := by
    rw [et, funext ev, funext ew]
    exact (hE.isUnit_volume_iff _).mpr ⟨B,hB⟩
  obtain ⟨s,hs,hs'⟩ := (hE.regAt_volume ht).exists_inv hu
  have he : hE.volume η (fun i => t i η) * (show X.Os η from s η) = 1 := (genericGen x).mem_of_nhds hs'
  rw [et] at he
  have hφ := LineBundle.toMod_regAt.mp (φ.regAt (fun _ => u.ker.mod.regAt_wedge hv))
  have hu' := hM.regAt_volume (fun i => u.regAt (hw i))
  rw [div_eq_mul_inv]
  refine ⟨_,hφ.mul ((hu'.mul hs).pow d),?_⟩
  change (show X.Os η from φ η (fun _ => Wedge.wedge (X.Os η) r (fun i => v i η))) *
    (hM.volume η (u η ∘ fun i => w i η) * (show X.Os η from s η)) ^ d = c
  rw [mul_pow, ← mul_assoc, hc, mul_assoc, ← mul_pow, he, one_pow, mul_one]

/-- A nonzero form on the generic kernel, regular as a sheaf map, gives
an effective comparison on a normal locally Noetherian integral scheme.
The kernel and image are both allowed to be singular. -/
theorem eff_det_of_kernel [IsLocallyNoetherian X] (hn : ∀ x, IsIntegrallyClosed (X.Os x))
    (u : E.Hom M) (hE : E.VBOfRank (r+n)) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) (φ : KernelForm u.ker.mod r d T) (hne : φ η ≠ 0) :
    Eff (T * (M.detLine / E.detLine) ^ d) := by
  obtain ⟨c,hc,h⟩ := generic_coefficient u hE hM hs φ hne
  let L := T * (M.detLine / E.detLine) ^ d
  have hv (x : X) (hx : IsDiscreteValuationRing (X.Os x)) :
      (show L.toMod η from c) ∈ Set.range ((genericGen x).actMod L.toMod) := by
    obtain ⟨s,hs,he⟩ := regular_coefficient u hE hM φ h x hx
    exact ⟨s x, ((genericGen x).actMod_regAt (LineBundle.toMod_regAt.mpr hs)).trans he⟩
  obtain ⟨s,hs,he⟩ := L.vb.exists_of_dvr (fun x => inferInstance) hn c hv
  exact eff_iff_atGen.mpr ⟨s,fun x => hs (Set.mem_univ x),fun e => hc (he.symm.trans e)⟩

/-- An ordinary morphism out of the exterior power is a form of degree one. -/
def KernelForm.linear (f : (K.exterior r).Hom T.toMod) : KernelForm K r 1 T where
  stalk x := MultilinearMap.ofSubsingleton (X.𝒪 x) _ _ (0 : Fin 1) (f x)
  good := (f.comp (ModSh.proj (fun _ : Fin 1 => K.exterior r) 0)).good

/-- A map defined only on the kernel suffices. It need not extend to the
source of `u` and it may degenerate away from the generic point. -/
theorem eff_det_of_kernel_map [IsLocallyNoetherian X] (hn : ∀ x, IsIntegrallyClosed (X.Os x))
    (u : E.Hom M) (hE : E.VBOfRank (r+n)) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) {B : ModSh.{0,0,0} X.𝒪} (hB : B.VBOfRank r)
    (v : u.ker.mod.Hom B) (hi : Function.Injective (v η)) :
    Eff (B.detLine * (M.detLine / E.detLine)) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  have hr : finrank (X.𝒪 η) (LinearMap.ker (u η)) = r := by
    have he := (u η).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, hM.finrank η, hE.finrank η] at he
    omega
  let b := finBasisOfFinrankEq (X.𝒪 η) (LinearMap.ker (u η)) hr
  let f := hB.detEquiv.toHom.comp (v.exterior r)
  have hne : KernelForm.linear f η ≠ 0 := by
    intro hz
    apply LogDifferential.volume_ne_zero hB (x := η)
      (b.linearIndependent.map' (v η) (LinearMap.ker_eq_bot.mpr hi))
    have h := DFunLike.congr_fun hz (fun _ => Wedge.wedge (X.𝒪 η) r b)
    change hB.detLinearEquiv η (v.exterior r η (Wedge.wedge (X.𝒪 η) r b)) = 0 at h
    rw [v.exterior_wedge] at h
    exact h
  simpa only [pow_one] using eff_det_of_kernel hn u hE hM hs (KernelForm.linear f) hne

/-- Two independent ways to control the kernel. The first tests sections of
powers of the dual determinant after a small big twist, directly on the
exterior sheaf. The second uses an embedding at the generic point into a
bundle with anti-approximable determinant. Neither test refers to the target
bundle, its determinant, the base line, or the comparison exponent. -/
inductive KernelBound (K : ModSh.{0,0,0} X.𝒪) (r : ℕ) : Prop where
  | forms (h : ∀ A : X.Line, Big A → ∀ s : ℕ, 0 < s → ∃ b : ℕ, 0 < b ∧
      ∃ φ : KernelForm K r (s*b) (A^b), φ η ≠ 0)
  | into {B : ModSh.{0,0,0} X.𝒪} (hB : B.VBOfRank r) (v : K.Hom B)
      (hi : Function.Injective (v η)) (hb : Approximable B.detLine⁻¹)

/-- Passage from kernel data to determinant comparison without any bundle
condition on the kernel or on the image. The rank is computed at the source. -/
theorem approximable_det_of_kernel [IsLocallyNoetherian X]
    (hn : ∀ x, IsIntegrallyClosed (X.Os x)) (u : E.Hom M) (hE : E.VBOfRank p)
    (hM : M.VBOfRank n) (hs : Function.Surjective (u η)) (hk : KernelBound u.ker.mod (p-n)) :
    Approximable (M.detLine / E.detLine) := by
  have h : E.VBOfRank (p-n+n) := by
    let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
    let := (hE.vb η).finite
    have hle : n ≤ p := by
      rw [← hM.finrank η, ← hE.finrank η]
      exact LinearMap.finrank_le_finrank_of_surjective hs
    rwa [Nat.sub_add_cancel hle]
  cases hk with
  | forms hf =>
    intro A hA s
    refine ⟨2, by decide, ?_⟩
    by_cases hz : s = 0
    · simpa only [hz, pow_zero, one_pow, mul_one] using hA.qEff
    obtain ⟨b,hb,φ,hφ⟩ := hf A hA (s*2) (by omega)
    refine ⟨b,hb,?_⟩
    rw [mul_pow, ← pow_mul, ← pow_mul, ← Nat.mul_assoc]
    exact eff_det_of_kernel hn u h hM hs φ hφ
  | into hB v hi hb =>
    have he := eff_det_of_kernel_map hn u h hM hs hB v hi
    simpa only [inv_mul_cancel_left] using hb.mul_eff he

/-! ## Joint contraction for an arbitrary finite string of Hodge pieces -/

variable {F G : ModSh.{0,0,0} X.𝒪}

/-- One arrow from `E` to the next graded piece `F`, with a bundle `G`
of functionals separating `F` at the generic point. -/
structure Arrow (M E F : ModSh.{0,0,0} X.𝒪) where
  G : ModSh.{0,0,0} X.𝒪
  p : ℕ
  q : ℕ
  hE : E.VBOfRank p
  hG : G.VBOfRank q
  θ : E.Hom (F.tensor M)
  ev : G.Pairing F X.𝒪.self
  sep : ∀ a b : F η, (∀ g : G η, ev η g a = ev η g b) → a = b

/-- Adjacent arrows share their intermediate piece. No length bound or
injectivity on an individual graded piece is imposed. -/
inductive Grading (M : ModSh.{0,0,0} X.𝒪) : ModSh.{0,0,0} X.𝒪 → Type 1 where
  | last {E F : ModSh.{0,0,0} X.𝒪} (a : Arrow M E F) : Grading M E
  | cons {E F : ModSh.{0,0,0} X.𝒪} (a : Arrow M E F) (tail : Grading M F) : Grading M E

namespace Grading

/-- The direct sum of all the contraction sources. -/
def source {E : ModSh.{0,0,0} X.𝒪} : Grading M E → ModSh.{0,0,0} X.𝒪
  | .last a => a.G.tensor E
  | .cons a t => (a.G.tensor E).prod t.source

/-- The sum takes values in a single copy of the cotangent bundle. -/
def contraction {E : ModSh.{0,0,0} X.𝒪} : (C : Grading M E) → C.source.Hom M
  | .last a => ks a.θ a.ev
  | .cons a t => (ks a.θ a.ev).coprod t.contraction

def rank {E : ModSh.{0,0,0} X.𝒪} : Grading M E → ℕ
  | .last a => a.q * a.p
  | .cons a t => a.q * a.p + t.rank

def weight {E : ModSh.{0,0,0} X.𝒪} : Grading M E → X.Line
  | .last a => a.G.detLine ^ a.p * E.detLine ^ a.q
  | .cons a t => (a.G.detLine ^ a.p * E.detLine ^ a.q) * t.weight

/-- Equality of every graded component of the two infinitesimal actions. -/
def agree {E : ModSh.{0,0,0} X.𝒪} (C : Grading M E) (δ ε : Dual (X.𝒪 η) (M η)) : Prop :=
  match C with
  | .last a => tangent a.θ η δ = tangent a.θ η ε
  | .cons a t => tangent a.θ η δ = tangent a.θ η ε ∧ t.agree δ ε

def Separates (C : Grading M E) : Prop := ∀ δ ε, C.agree δ ε → δ = ε

variable (C : Grading M E)

theorem vb : C.source.VBOfRank C.rank := by
  induction C with
  | last a => exact a.hG.tensor a.hE
  | cons a _ ih => exact (a.hG.tensor a.hE).prod ih

theorem detLine : C.source.detLine.Isomorphic C.weight := by
  induction C with
  | last a => exact detLine_tensor a.hG a.hE
  | cons a t ih =>
    exact (detLine_prod (a.hG.tensor a.hE) t.vb).trans ((detLine_tensor a.hG a.hE).mul ih)

private theorem agree_one (a : Arrow M E F) (δ ε : Dual (X.𝒪 η) (M η))
    (h : ∀ z, δ (ks a.θ a.ev η z) = ε (ks a.θ a.ev η z)) :
    tangent a.θ η δ = tangent a.θ η ε := by
  apply LinearMap.ext
  intro e
  apply a.sep
  intro g
  rw [← eval_ks, ← eval_ks]
  exact h _

private theorem agree_of_dual (δ ε : Dual (X.𝒪 η) (M η))
    (h : ∀ z, δ (C.contraction η z) = ε (C.contraction η z)) : C.agree δ ε := by
  induction C with
  | last a => exact agree_one a δ ε h
  | cons a t ih =>
    constructor
    · apply agree_one a δ ε
      intro z
      have hz := h (z,0)
      change δ (ks a.θ a.ev η z + t.contraction η 0) = ε (ks a.θ a.ev η z + t.contraction η 0) at hz
      rwa [map_zero, add_zero] at hz
    · apply ih
      intro z
      have hz := h (0,z)
      change δ (ks a.θ a.ev η 0 + t.contraction η z) = ε (ks a.θ a.ev η 0 + t.contraction η z) at hz
      rwa [map_zero, zero_add] at hz

/-- Joint injectivity suffices even when each individual arrow has a
nontrivial tangent kernel. -/
theorem surjective (hi : C.Separates) : Function.Surjective (C.contraction η) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  apply LinearMap.dualMap_injective_iff.mp
  intro δ ε he
  exact hi δ ε (C.agree_of_dual δ ε (fun z => DFunLike.congr_fun he z))

/-! ## Testing maximal rank at a single point -/

private theorem dual_one (a : Arrow M E F) (δ ε : Dual (X.𝒪 η) (M η))
    (h : tangent a.θ η δ = tangent a.θ η ε) (z : (a.G.tensor E) η) :
    δ (ks a.θ a.ev η z) = ε (ks a.θ a.ev η z) := by
  change a.G η ⊗[X.𝒪 η] E η at z
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]
  | tmul g e => rw [eval_ks, eval_ks, h]

private theorem dual_of_agree (δ ε : Dual (X.𝒪 η) (M η)) (h : C.agree δ ε)
    (z : C.source η) : δ (C.contraction η z) = ε (C.contraction η z) := by
  induction C with
  | last a => exact dual_one a δ ε h z
  | cons a t ih =>
    change tangent a.θ η δ = tangent a.θ η ε ∧ t.agree δ ε at h
    change δ (ks a.θ a.ev η z.1 + t.contraction η z.2) =
      ε (ks a.θ a.ev η z.1 + t.contraction η z.2)
    rw [map_add, map_add, dual_one a δ ε h.1, ih h.2]

/-- One nonzero maximal minor at one stalk suffices. The minor need not
be a unit there. The columns may come from different graded pieces. -/
theorem separates_of_independent (hM : M.VBOfRank n) {x : X}
    (v : Fin n → C.source x) (hi : LinearIndependent (X.Os x) (C.contraction x ∘ v)) :
    C.Separates := by
  let : Field (X.Os η) := X.fieldGeneric
  choose z hz ez using fun i => C.source.exists_regAt (v i)
  have hreg := hM.regAt_volume (fun i => C.contraction.regAt (hz i))
  have hn : hM.volume η (fun i => C.contraction η (z i η)) ≠ 0 := by
    intro he
    apply LogDifferential.volume_ne_zero hM (x := x) hi
    have hx := hreg.eq_apply (M.detLine.reg_zero x) he
    rw [← funext ez]
    exact hx
  obtain ⟨b,hb⟩ := (hM.isUnit_volume_iff _).mp (isUnit_iff_ne_zero.mpr hn)
  intro δ ε h
  apply b.ext
  intro i
  rw [hb]
  exact C.dual_of_agree δ ε h _

/-- A basis of the target at any one point can be lifted independently. -/
theorem separates_of_stalk (hM : M.VBOfRank n) {x : X}
    (hs : Function.Surjective (C.contraction x)) : C.Separates := by
  obtain ⟨b⟩ := hM.exists_os_basis x
  choose v hv using fun i => hs (b i)
  refine C.separates_of_independent hM (x := x) v ?_
  rw [show C.contraction x ∘ v = ⇑b from funext hv]
  exact b.linearIndependent

section Fiber
variable {k : Type} [Field k] {x : X} [Algebra (X.Os x) k]

/-- Vanishing of the entries of a graded derivative in a tangent direction.
All the tests are on elementary tensors, one graded piece at a time. -/
def kills {E : ModSh.{0,0,0} X.𝒪} (C : Grading M E) (δ : M x →ₗ[X.Os x] k) : Prop :=
  match C with
  | .last a => ∀ g e, δ (ks a.θ a.ev x (g ⊗ₜ[X.Os x] e)) = 0
  | .cons a t => (∀ g e, δ (ks a.θ a.ev x (g ⊗ₜ[X.Os x] e)) = 0) ∧ t.kills δ

private theorem kills_of_zero (δ : M x →ₗ[X.Os x] k)
    (h : ∀ z, δ (C.contraction x z) = 0) : C.kills δ := by
  induction C with
  | last a => exact fun g e => h (g ⊗ₜ[X.Os x] e)
  | cons a t ih =>
    constructor
    · intro g e
      have he := h (g ⊗ₜ[X.Os x] e,0)
      change δ (ks a.θ a.ev x (g ⊗ₜ[X.Os x] e) + t.contraction x 0) = 0 at he
      rwa [map_zero, add_zero] at he
    · apply ih
      intro z
      have he := h (0,z)
      change δ (ks a.θ a.ev x 0 + t.contraction x z) = 0 at he
      rwa [map_zero, zero_add] at he

/-- Dual Nakayama on one fibre turns detection of nonzero tangent
vectors by the graded entries into separation on the generic stalk. -/
theorem separates_of_fiber [IsLocalHom (algebraMap (X.Os x) k)] (hM : M.VBOfRank n)
    (hi : ∀ δ : M x →ₗ[X.Os x] k, C.kills δ → δ = 0) : C.Separates := by
  let := Module.Finite.of_basis (hM.exists_os_basis x).some
  apply C.separates_of_stalk hM (x := x)
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.span_eq (LinearMap.range (C.contraction x))]
  exact IsLocalRing.span_eq_top_of_dual_field (A := X.Os x) (K := k) (v := C.contraction x)
    (fun δ h => hi δ (C.kills_of_zero δ h))

end Fiber

/-- A test at a single complex point with the actual stalk evaluation
as scalar map. It uses the common kernel of all the matrix entries. -/
def DetectsAt (x : X.pt ℂ) : Prop :=
  letI := x.evalOs.toAlgebra
  ∀ δ : M x.support →ₗ[X.Os x.support] ℂ, C.kills δ → δ = 0

theorem separates_of_point (hM : M.VBOfRank n) (x : X.pt ℂ) (hi : C.DetectsAt x) :
    C.Separates := by
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (X.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  exact C.separates_of_fiber (x := x.support) (k := ℂ) hM hi

end Grading

/-- If the kernel itself is a bundle, its rank follows from generic
surjectivity. In particular, local freeness of the image is unnecessary. -/
theorem KernelBound.of_vb (u : E.Hom M) (hE : E.VBOfRank p) (hM : M.VBOfRank n)
    (hs : Function.Surjective (u η)) (hk : u.ker.mod.VB)
    (hb : Approximable u.ker.mod.detLine⁻¹) : KernelBound u.ker.mod (p-n) := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hE.vb η).finite
  have hr : finrank (X.𝒪 η) (u.ker.mod η) = p-n := by
    change finrank (X.𝒪 η) (LinearMap.ker (u η)) = p-n
    have he := (u η).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, hM.finrank η, hE.finrank η] at he
    omega
  exact .into (hr ▸ rank_of_vb hk) (.id _) (fun _ _ h => h) hb

variable {π : X ⟶ Sp ℂ} {D : Set X}

omit [IsIntegral X] in
private theorem approx_iso {A B : X.Line} (e : A.Isomorphic B) (h : Approximable A) :
    Approximable B := by
  intro L hl s
  obtain ⟨t,ht,hq⟩ := h L hl s
  exact ⟨t,ht,((LineBundle.Isomorphic.refl L).mul ((e.pow s).pow t)).qEff_iff.mp hq⟩

/-- A generically surjective logarithmic map with controlled kernel.
Only the determinant of the source is compared with the fixed line. -/
theorem log_det_of_kernel (h : SNCN π D n) (u : E.Hom (logCotangent π D))
    (hE : E.VBOfRank p) (hs : Function.Surjective (u η))
    (hk : KernelBound u.ker.mod (p-n)) {A : X.Line} (e : E.detLine.Isomorphic A)
    (hw : Approximable (A ^ l / H)) : Approximable (logCanonical π D ^ l / H) := by
  have := h.dim.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian π
  have ha := approximable_det_of_kernel (normal_of_smooth π) u hE h.logCot hs hk
  have hc : Approximable (logCanonical π D / A) := by
    rw [div_eq_mul_inv] at ha ⊢
    exact approx_iso (h.logCanonical_iso.symm.mul e.inv) ha
  simpa only [div_pow, div_mul_div_cancel] using approx_mul (approx_pow hc l) hw

/-- Rectangular case with an arbitrary sheaf kernel and image. -/
theorem approximable_ks_of_kernel (h : SNCN π D n) (hG : G.VBOfRank q) (hE : E.VBOfRank p)
    (θ : E.Hom (F.tensor (logCotangent π D))) (ev : G.Pairing F X.𝒪.self)
    (hs : Function.Surjective (ks θ ev η)) (hk : KernelBound (ks θ ev).ker.mod (q*p-n))
    (hw : Approximable ((G.detLine ^ p * E.detLine ^ q) ^ l / H)) :
    Approximable (logCanonical π D ^ l / H) :=
  log_det_of_kernel h _ (hG.tensor hE) hs hk (detLine_tensor hG hE) hw

/-- A single kernel for all graded pieces. Its generic rank is the sum of
all tensor ranks minus the dimension of the model. -/
theorem Grading.determinant (C : Grading (logCotangent π D) E) (h : SNCN π D n)
    (hi : C.Separates) (hk : KernelBound C.contraction.ker.mod (C.rank-n))
    (hw : Approximable (C.weight ^ l / H)) : Approximable (logCanonical π D ^ l / H) :=
  log_det_of_kernel h _ C.vb (C.surjective hi) hk C.detLine hw

/-- Graded Higgs data on one model. The three tests concern the joint
period differential, its contraction kernel and the graded weight. -/
def GradedCriterion (π : X ⟶ Sp ℂ) (D : Set X) (H : X.Line) (l n : ℕ) : Prop :=
  ∃ (E : ModSh.{0,0,0} X.𝒪) (C : Grading (logCotangent π D) E),
    C.Separates ∧ KernelBound C.contraction.ker.mod (C.rank-n) ∧ Approximable (C.weight ^ l / H)

/-- Build the model criterion directly from one complex point. -/
theorem GradedCriterion.of_point (C : Grading (logCotangent π D) E) (h : SNCN π D n)
    (x : X.pt ℂ) (hi : C.DetectsAt x) (hk : KernelBound C.contraction.ker.mod (C.rank-n))
    (hw : Approximable (C.weight ^ l / H)) : GradedCriterion π D H l n :=
  ⟨E,C,C.separates_of_point h.logCot x hi,hk,hw⟩

theorem GradedCriterion.determinant (h : GradedCriterion π D H l n) (hn : SNCN π D n) :
    Approximable (logCanonical π D ^ l / H) := by
  obtain ⟨_,C,hi,hk,hw⟩ := h
  exact C.determinant hn hi hk hw

end
end Positive.Active.Higgs

open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia
namespace Positive.Active
open TransverseOrders OrderComparison BoundaryDetection Resolved

variable {O A Y : SchFT ℂ} {j : O ⟶ Y} {ρ : A ⟶ O}
    {test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop}
    {H : Y.X.Line} {l : ℕ}

/-- The test and the chosen active divisor may be arbitrary. Only the
base line and its exponent are fixed across models. -/
def GradedFor (j : O ⟶ Y) (ρ : A ⟶ O)
    (test : ∀ {Z : SchFT ℂ} {μ : Z ⟶ Y}, Arc μ (Set.range j.hom)ᶜ → Prop)
    (H : Y.X.Line) (l : ℕ) : Prop :=
  ∀ (Z : SchFT ℂ) [IsIntegral Z.X] [Smooth Z.π] [IsProjective Z.π]
    (w : A ⟶ Z) [IsOpenImmersion w.hom] (μ : Z ⟶ Y) [IsProjective μ.hom],
    DenseRange w.hom → w ≫ μ = ρ ≫ j → IsPullback ρ.hom w.hom j.hom μ.hom →
      ∀ P : Split μ (Set.range j.hom)ᶜ test,
        Higgs.GradedCriterion (μ.hom ≫ Y.π) P.divisor (μ.hom.lineMap H) l (dim Z.X)

/-- The joint graded criterion supplies the positivity input of `local_cover_of_test`. -/
theorem comparison_of_graded (h : GradedFor j ρ test H l) : ComparisonFor j ρ test H l := by
  intro Z hz hsm hp w hw μ hμ hd hc hb P
  exact (h Z w μ hd hc hb P).determinant (Higgs.sncn_of_dim P.crossings)

#print axioms Higgs.eff_det_of_kernel
#print axioms Higgs.eff_det_of_kernel_map
#print axioms Higgs.approximable_det_of_kernel
#print axioms Higgs.KernelBound.of_vb
#print axioms Higgs.log_det_of_kernel
#print axioms Higgs.approximable_ks_of_kernel
#print axioms Higgs.Grading.detLine
#print axioms Higgs.Grading.surjective
#print axioms Higgs.Grading.separates_of_independent
#print axioms Higgs.Grading.separates_of_stalk
#print axioms Higgs.Grading.separates_of_fiber
#print axioms Higgs.Grading.separates_of_point
#print axioms Higgs.Grading.determinant
#print axioms Higgs.GradedCriterion.of_point
#print axioms Higgs.GradedCriterion.determinant
#print axioms GradedFor
#print axioms comparison_of_graded
end Positive.Active
