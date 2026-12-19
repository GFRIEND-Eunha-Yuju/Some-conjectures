import ConeCanonicalClass

/-!
# Canonical descent on the affine complex quotient in §7

The actual canonical sections on the big open form a self-dual module via
multiplication and the normalized bicanonical frame. Here we check that the
resulting isomorphism with the double dual is the evaluation map. Base
change of this finite reflexive module gives the canonical line on the open.
The reflexive square has an intrinsic generator test at every base stalk.
-/
noncomputable section
namespace Q478.Cone.QuotientModel.Resolution.ComplexCharts
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Vojta.Geometry Scheme.IdealSheafData Q478.Branch ComplexFibre
open scoped nonZeroDivisors TensorProduct
open Index Divisorial CanonicalClass
set_option synthInstance.maxSize 4800
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000
namespace CanonicalDescent
attribute [local instance] CanonicalClass.rawMod CanonicalClass.commD

/-- Multiplication of canonical sections followed by division by the frame. -/
def duality : M →ₗ[D] Module.Dual D M := TensorProduct.curry (R := D) (R₂ := D)
  (σ₁₂ := RingHom.id D) pairing

lemma duality_eq (s t : M) : j.spCoord (duality s t) * frame.val = s.val * t.val :=
  pairing_eq s t

lemma duality_symm (s t : M) : duality s t = duality t s := symm_pair s t

lemma unit_section (z : U) : ∃ s : M, IsUnit (s.val z) := by
  obtain ⟨s,hs,hu⟩ := generated z
  exact ⟨⟨s,hs⟩,hu⟩

lemma duality_injective : Function.Injective duality := by
  intro s t e
  apply Subtype.ext
  funext z
  obtain ⟨u,hu⟩ := unit_section z
  apply hu.mul_right_cancel
  exact congrFun ((duality_eq s u).symm.trans (e.symm ▸ duality_eq t u :
    j.spCoord (duality s u) * frame.val = t.val * u.val)) z

/-- A functional has a coefficient in each local canonical frame. The same
coefficient works for every test section, by the equality of cross products. -/
lemma represent_at (φ : Module.Dual D M) (z : U) :
    ∃ b : U.Os z, ∀ t : M, t.val z * b = j.spCoord (φ t) z * frame.val z := by
  obtain ⟨s,hu⟩ := unit_section z
  obtain ⟨a,ha⟩ := isUnit_iff_exists_inv.mp hu
  refine ⟨a * (j.spCoord (φ s) z * frame.val z), fun t => ?_⟩
  have e := congrArg φ (CanonicalClass.swap s s t)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e
  have he := congrArg (fun d : D => frame.val * j.spCoord d) e
  rw [map_mul, map_mul, ← mul_assoc, mul_comm frame.val, pairing_eq,
    ← mul_assoc _ _ (j.spCoord (φ s)), mul_comm frame.val, pairing_eq] at he
  have eq : s.val z * j.spCoord (φ t) z = t.val z * j.spCoord (φ s) z := by
    apply hu.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc]
    exact congrFun he z
  rw [mul_left_comm, ← mul_assoc (t.val z), ← eq, mul_assoc (s.val z),
    ← mul_assoc, mul_comm a, ha, one_mul]

/-- The representatives glue to a regular section since their products with
local generating sections are regular sections of the square. -/
theorem duality_surjective : Function.Surjective duality := by
  intro φ
  choose b hb using represent_at φ
  have eq (t : M) : t.val * b = j.spCoord (φ t) * frame.val := funext fun z => hb z t
  have reg : ω.Reg b := by
    intro z
    obtain ⟨t,hu⟩ := unit_section z
    apply LineBundle.RegAt.of_mul (L := ω) (s := t.val) _ (t.property z) hu
    rw [eq, ← pow_two]
    exact (scale (φ t)).property z
  let s : M := ⟨b,reg⟩
  refine ⟨s,LinearMap.ext fun t => ?_⟩
  apply trivialization.injective
  apply Subtype.ext
  exact (duality_eq s t).trans ((mul_comm s.val t.val).trans (eq t))

def selfDual : M ≃ₗ[D] Module.Dual D M :=
  LinearEquiv.ofBijective duality ⟨duality_injective, duality_surjective⟩

/-- Reflexivity of the first canonical module, via the natural evaluation. -/
theorem canonical_reflexive : Module.IsReflexive D M := by
  constructor
  constructor
  · intro s t e
    apply duality_injective
    apply LinearMap.ext
    intro u
    exact (duality_symm s u).trans ((show duality u s = duality u t from
      DFunLike.congr_fun e (duality u)).trans (duality_symm u t))
  · intro F
    obtain ⟨s,hs⟩ := duality_surjective (F.comp duality)
    refine ⟨s, LinearMap.ext fun φ => ?_⟩
    obtain ⟨t,rfl⟩ := duality_surjective φ
    exact (duality_symm t s).trans (DFunLike.congr_fun hs t)

open private ft_X from ConeBirational

/-- A finite set of local frames embeds all canonical sections into a finite
free module by pairing, so Noetherianity gives coherence on the affine base. -/
theorem canonical_finite : Module.Finite D M := by
  have := ft_X
  have := LocallyOfFiniteType.isLocallyNoetherian πX
  have : IsNoetherianRing D := (isLocallyNoetherian_Spec (R := CommRingCat.of D)).mp this
  have : IsNoetherian (Sp D) := AlgebraicGeometry.IsNoetherian.mk
  have : CompactSpace U := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact (punctured : Set (Sp D)))
  obtain ⟨ι,hι,t,ht⟩ := generated.exists_generates
  let s (i : ι) : M := ⟨t i, ht.reg i⟩
  let f : M →ₗ[D] (ι → D) := LinearMap.pi fun i => duality (s i)
  apply Module.Finite.of_injective f
  intro a b he
  apply Subtype.ext
  funext z
  obtain ⟨i,hi⟩ := ht.exists_isUnit z
  apply hi.mul_left_cancel
  have eq : duality (s i) a = duality (s i) b := congrFun he i
  exact congrFun ((duality_eq (s i) a).symm.trans (by rw [eq,duality_eq])) z

section BaseChange
variable {R A N : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N] [Module R N]

private def tensorEval (g : N →ₗ[R] A) : A ⊗[R] N →ₗ[A] A :=
  TensorProduct.AlgebraTensorModule.lift (LinearMap.toSpanSingleton A _ g)

private lemma tensor_bijective (g : N →ₗ[R] A) (s : N) (hu : IsUnit (g s))
    (a : R) (ha : IsUnit (algebraMap R A a)) (hs : ∀ t : N, ∃ b : R, a • t = b • s) :
    Function.Bijective (tensorEval g) := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp ha
  have gen (w : A ⊗[R] N) : ∃ c : A, w = c ⊗ₜ[R] s := by
    induction w using TensorProduct.inductionOn with
    | tmul x t =>
      obtain ⟨b,he⟩ := hs t
      refine ⟨b • (d * x), ?_⟩
      rw [TensorProduct.smul_tmul, ← he, ← TensorProduct.smul_tmul, Algebra.smul_def,
        ← mul_assoc, hd, one_mul]
    | add _ _ h k =>
      obtain ⟨x,rfl⟩ := h
      obtain ⟨y,rfl⟩ := k
      exact ⟨x+y,(TensorProduct.add_tmul _ _ _).symm⟩
  constructor
  · intro w v e
    obtain ⟨x,rfl⟩ := gen w
    obtain ⟨y,rfl⟩ := gen v
    exact congrArg (fun c : A => c ⊗ₜ[R] s) (hu.mul_right_cancel (show x * g s = y * g s from e))
  · intro x
    obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
    refine ⟨(x * u) ⊗ₜ[R] s, ?_⟩
    change x * u * g s = x
    rw [mul_assoc, mul_comm u, he, mul_one]

end BaseChange

local instance stalkAlg (z : U) : Algebra D (U.Os z) := (j.spOs z).toAlgebra

local instance stalkMod (z : U) : Module D (U.Os z) :=
  @Algebra.toModule D (U.Os z) _ _ (stalkAlg z)

def germ (z : U) : M →ₗ[D] U.Os z where
  toFun s := s.val z
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

/-- Extending the affine module to the stalk on the smooth open recovers
exactly the canonical line in its given local coordinates. -/
def canonicalStalk (z : U) : U.Os z ⊗[D] M ≃ₗ[U.Os z] U.Os z :=
  LinearEquiv.ofBijective (tensorEval (A := U.Os z) (R := D) (N := M) (germ z)) (by
    obtain ⟨s,hu⟩ := unit_section z
    apply tensor_bijective (A := U.Os z) (R := D) (N := M) (germ z) s hu (duality s s)
    · change IsUnit (j.spCoord (duality s s) z)
      have he := congrFun (duality_eq s s) z
      rw [Pi.mul_apply,Pi.mul_apply] at he
      exact isUnit_of_mul_isUnit_left (show IsUnit (j.spCoord (duality s s) z * frame.val z) by
        rw [he]; exact hu.mul hu)
    · exact fun t => ⟨duality s t,CanonicalClass.swap s s t⟩)

theorem canonicalStalk_tmul (z : U) (a : U.Os z) (s : M) :
    canonicalStalk z (a ⊗ₜ[D] s) = a * s.val z := rfl

section Stalk
variable {R A N : Type} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup N] [Module R N]

private def baseCoord (e : N ≃ₗ[R] R) : A ⊗[R] N ≃ₗ[A] A :=
  (e.baseChange R A N R).trans (TensorProduct.AlgebraTensorModule.rid R A A)

private lemma baseCoord_one (e : N ≃ₗ[R] R) (t : N) :
    baseCoord (A := A) e (1 ⊗ₜ[R] t) = algebraMap R A (e t) := by
  change e t • (1 : A) = _
  rw [Algebra.smul_def,mul_one]

private lemma baseCoord_map {S : Type} [CommRing S] (f : R →+* S) (e : N ≃ₗ[R] R) (t : N) :
    letI := f.toAlgebra
    baseCoord (A := S) e ((1 : S) ⊗ₜ[R] t) = f (e t) := by
  letI := f.toAlgebra
  exact baseCoord_one (A := S) e t

private lemma span_iff_unit (e : N ≃ₗ[R] R) (v : N) :
    Submodule.span R {v} = ⊤ ↔ IsUnit (e v) := by
  constructor
  · intro h
    have hm : e.symm 1 ∈ Submodule.span R {v} := by rw [h]; exact Submodule.mem_top
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp hm
    have he := congrArg e ha
    rw [map_smul, smul_eq_mul, e.apply_symm_apply] at he
    exact isUnit_of_mul_isUnit_right (show IsUnit (a * e v) by rw [he]; exact isUnit_one)
  · intro hu
    obtain ⟨u,he⟩ := isUnit_iff_exists_inv.mp hu
    apply top_unique
    intro t _
    apply Submodule.mem_span_singleton.mpr
    refine ⟨e t * u, e.injective ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, mul_comm u, he, mul_one]
end Stalk

local instance baseAlg (x : Sp D) : Algebra D ((Sp D).Os x) :=
  ((Sp D).ptOs x).toRingHom.toAlgebra

/-- Coordinates on the localized reflexive square, also at singular points. -/
def localCoeff (x : Sp D) : (Sp D).Os x ⊗[D] H ≃ₗ[(Sp D).Os x] (Sp D).Os x :=
  baseCoord (R := D) (A := (Sp D).Os x) (N := H) coefficient

lemma localCoeff_one (x : Sp D) (ξ : H) :
    localCoeff x ((1 : (Sp D).Os x) ⊗ₜ[D] ξ) = ((Sp D).ptOs x).toRingHom (coefficient ξ) :=
  baseCoord_map (R := D) (S := (Sp D).Os x) (N := H) ((Sp D).ptOs x).toRingHom coefficient ξ

theorem local_generator_iff (x : Sp D) (α : (Sp D).Os x ⊗[D] H) :
    Submodule.span ((Sp D).Os x) {α} = ⊤ ↔ IsUnit (localCoeff x α) :=
  span_iff_unit (localCoeff x) α

end CanonicalDescent
end Q478.Cone.QuotientModel.Resolution.ComplexCharts
