import DengKernelComparison
import Mathlib.LinearAlgebra.TensorPower.Symmetric
import OAI.NumberTheory.Vojta.Geometry.Logarithmic.SmoothDifferentials

/-! # Clearing logarithmic poles in the last Higgs iterate

Use the reduced Cartier ideal itself, including at crossings. The symmetric power here is the
permutation quotient, not just the set of pure powers. The `Deng.power` version keeps the
coefficient sheaf of the outgoing kernel separate from the cotangent factors.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Module
open scoped TensorProduct
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
namespace Positive.Active.Deng
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 5500
set_option synthInstance.maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

namespace SymBoundary

section Linear
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The map on symmetric powers induced by a linear map, descending through permutations. -/
def symMap (k : ℕ) (f : M →ₗ[R] N) : Sym[R]^k M →ₗ[R] Sym[R]^k N := by
  let F := (SymmetricPower.mk R (Fin k) N).comp (PiTensorProduct.map fun _ : Fin k ↦ f)
  let u := (addConGen (SymmetricPower.Rel R (Fin k) M)).lift F.toAddMonoidHom (by
    apply AddCon.addConGen_le.mpr
    intro a b h
    apply (AddCon.ker_rel _).mpr
    change F a = F b
    cases h with
    | perm e v =>
      simp only [F, LinearMap.comp_apply, PiTensorProduct.map_tprod]
      exact (SymmetricPower.tprod_equiv e (fun i ↦ f (v i))).symm)
  refine { __ := u, map_smul' := fun r z ↦ ?_ }
  obtain ⟨y, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk R (Fin k) M) z
  exact map_smul F r y

@[simp] theorem symMap_tprod (k : ℕ) (f : M →ₗ[R] N) (v : Fin k → M) :
    symMap k f (SymmetricPower.tprod R v) = SymmetricPower.tprod R (fun i ↦ f (v i)) :=
  congrArg (SymmetricPower.mk R (Fin k) N) (PiTensorProduct.map_tprod (fun _ ↦ f) v)

/-- A scalar composite on differentials acts by its k-th power on the entire quotient. -/
theorem symMap_scalar {f : M →ₗ[R] N} {g : N →ₗ[R] M} {a : R}
    (h : ∀ v, f (g v) = a • v) {k : ℕ} (w : Sym[R]^k N) :
    symMap k f (symMap k g w) = a ^ k • w := by
  have hw : w ∈ Submodule.span R (Set.range (SymmetricPower.tprod R (ι := Fin k) (M := N))) := by
    rw [SymmetricPower.span_tprod_eq_top]
    exact Submodule.mem_top
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, rfl⟩ := hw
    simp only [symMap_tprod, h]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (SymmetricPower.tprod R).map_smul_univ (fun _ : Fin k ↦ a) v
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | smul b x _ hx => rw [map_smul, map_smul, hx, smul_comm]

variable {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]

private theorem tensor_scalar {f : M →ₗ[R] N} {g : N →ₗ[R] M} {a : R}
    {u : P →ₗ[R] Q} {v : Q →ₗ[R] P} {b : R}
    (h : ∀ y, f (g y) = a • y) (e : ∀ z, u (v z) = b • z) (w : N ⊗[R] Q) :
    TensorProduct.map f u (TensorProduct.map g v w) = (a * b) • w := by
  induction w using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, smul_add]
  | tmul x y =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, h, e, TensorProduct.smul_tmul_smul]

private theorem with_coeff {f : P →ₗ[R] Q} {g : Q →ₗ[R] P} {b : R}
    (e : ∀ z, f (g z) = b • z) (w : M ⊗[R] Q) :
    TensorProduct.map LinearMap.id f (TensorProduct.map LinearMap.id g w) = b • w := by
  let i : Module.End R M := LinearMap.id
  have hi (v : M) : i (i v) = (1 : R) • v := (one_smul _ _).symm
  simpa only [one_mul] using tensor_scalar hi e w

end Linear

variable {X : Scheme.{0}} {𝕜 : Type} [Field 𝕜] {π : X ⟶ Sp 𝕜} {D : Set X}
  {k ℓ : ℕ} {x : X}

/-- The ordinary-to-logarithmic differential morphism over the identity. -/
def incl (π : X ⟶ Sp 𝕜) (D : Set X) : (cotangent π).Hom (logCotangent π D) :=
  (logCotangent.inclusion π D).homId

/-- In log coordinates the inclusion is diagonal with entries `z i`. The product generates
`I_D` even at crossings, so every `t ∈ I_D` clears each entry, in both directions. -/
theorem clear_one (h : SNC π D) {t : X.𝒪 x} (ht : t ∈ (boundaryIdeal D).stalk x) :
    ∃ g : logCotangent π D x →ₗ[X.𝒪 x] cotangent π x,
      (∀ v, incl π D x (g v) = t • v) ∧ (∀ u, g (incl π D x u) = t • u) := by
  obtain ⟨z, c⟩ := h.exists_logChart x rfl
  obtain ⟨m, _, e⟩ := c.freeGenerators h.nc
  obtain rfl : z = logCotangent.α D x ∘ m := (funext e).symm
  obtain ⟨b, hb⟩ := logCotangent.exists_basis h.nc m c
  let d := cotangent.basis c.chart
  let z := logCotangent.α D x ∘ m
  have hd (i) : incl π D x (d i) = z i • b i := by
    rw [show d i = cotangent.dx π x (z i) from cotangent.basis_apply c.chart i, hb]
    exact (logCotangent.inclusion_dx π D x (z i)).trans (logCotangent.dx_α π D (m i))
  rw [c.eqn, Ideal.mem_span_singleton] at ht
  have hdiv (i) : z i ∣ t := (Finset.dvd_prod_of_mem z (Finset.mem_univ i)).trans ht
  choose a ha using hdiv
  let g := b.constr (X.Os x) (fun i ↦ a i • d i)
  have hg (i) : g (b i) = a i • d i := b.constr_basis _ _ i
  have h₁ : (incl π D x).comp g =
      t • (LinearMap.id : Module.End (X.𝒪 x) (logCotangent π D x)) := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply, hg, map_smul, hd, smul_smul, mul_comm, ← ha]
    rfl
  have h₂ : g.comp (incl π D x) =
      t • (LinearMap.id : Module.End (X.𝒪 x) (cotangent π x)) := by
    apply d.ext
    intro i
    rw [LinearMap.comp_apply, hd, map_smul, hg, smul_smul, ← ha]
    rfl
  exact ⟨g, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

/-- `t^ℓ Sym^k Ω¹(log D) ⊆ im(Sym^k Ω¹)` for the actual reduced boundary ideal.
No averaging by `k!`, freeness of a coefficient module, or restriction to pure powers. -/
theorem clear_symmetric (h : SNC π D) {t : X.𝒪 x} (ht : t ∈ (boundaryIdeal D).stalk x)
    (hk : k ≤ ℓ) (w : Sym[X.𝒪 x]^k (logCotangent π D x)) :
    t ^ ℓ • w ∈ LinearMap.range (symMap k (incl π D x)) := by
  obtain ⟨g, hg, _⟩ := clear_one h ht
  refine ⟨t ^ (ℓ - k) • symMap k g w, ?_⟩
  rw [map_smul, symMap_scalar hg w, smul_smul, ← pow_add, Nat.sub_add_cancel hk]

/-- The whole ideal power acts through ordinary symmetric tensors, not just a chosen
local equation. In particular this applies to the canonical reduced boundary section. -/
theorem clear_ideal (h : SNC π D) {r : X.𝒪 x} (hr : r ∈ (boundaryIdeal D ^ ℓ).stalk x)
    (hk : k ≤ ℓ) (w : Sym[X.𝒪 x]^k (logCotangent π D x)) :
    r • w ∈ LinearMap.range (symMap k (incl π D x)) := by
  have hc := cuts_boundary h.nc.isCartier
  rw [(hc.pow ℓ).stalk x, Pi.pow_apply, Ideal.mem_span_singleton] at hr
  obtain ⟨a, rfl⟩ := hr
  have ht : boundarySection D x ∈ (boundaryIdeal D).stalk x := by
    rw [hc.stalk x, Ideal.mem_span_singleton]
  rw [mul_comm, mul_smul]
  exact Submodule.smul_mem _ a (clear_symmetric h ht hk w)

/-- With arbitrary coefficients, for example a stalk of the outgoing Higgs kernel. -/
theorem clear_symmetric_with (h : SNC π D) {t : X.𝒪 x} (ht : t ∈ (boundaryIdeal D).stalk x)
    (hk : k ≤ ℓ) {V : Type} [AddCommGroup V] [Module (X.𝒪 x) V]
    (w : V ⊗[X.𝒪 x] Sym[X.𝒪 x]^k (logCotangent π D x)) :
    t ^ ℓ • w ∈ LinearMap.range
      (TensorProduct.map (LinearMap.id : Module.End (X.𝒪 x) V) (symMap k (incl π D x))) := by
  obtain ⟨g, hg, _⟩ := clear_one h ht
  have H := with_coeff (symMap_scalar (k := k) hg) w
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ ⟨_, H⟩

variable {M N K : ModSh.{0,0,0} X.𝒪}

/-- Functoriality for the right-associated powers in `Chain.κ`. -/
def powerMap (f : M.Hom N) : (k : ℕ) → (power M k).Hom (power N k)
  | 0 => .id X.𝒪.self
  | k+1 => f.tensor (powerMap f k)

private theorem power_scalar {f : M.Hom N} {g : N x →ₗ[X.𝒪 x] M x} {t : X.𝒪 x}
    (h : ∀ v, f x (g v) = t • v) (e : ∀ u, g (f x u) = t • u) (k : ℕ) :
    ∃ r : power N k x →ₗ[X.𝒪 x] power M k x,
      (∀ w, powerMap f k x (r w) = t ^ k • w) ∧ (∀ w, r (powerMap f k x w) = t ^ k • w) := by
  induction k with
  | zero =>
    refine ⟨LinearMap.id, fun w ↦ ?_, fun w ↦ ?_⟩ <;> rw [pow_zero, one_smul] <;> rfl
  | succ k ih =>
    obtain ⟨r, hr, er⟩ := ih
    refine ⟨TensorProduct.map g r, fun w ↦ ?_, fun w ↦ ?_⟩
    · rw [pow_succ']
      exact tensor_scalar h hr w
    · rw [pow_succ']
      exact tensor_scalar e er w

/-- No freeness hypothesis on `K` (in particular, it may be the last outgoing kernel). -/
theorem clear_tensor (h : SNC π D) {t : X.𝒪 x} (ht : t ∈ (boundaryIdeal D).stalk x)
    (hk : k ≤ ℓ) (w : (K.tensor (power (logCotangent π D) k)) x) :
    t ^ ℓ • w ∈ LinearMap.range (((ModSh.Hom.id K).tensor (powerMap (incl π D) k)) x) := by
  obtain ⟨g, hg, eg⟩ := clear_one h ht
  obtain ⟨r, hr, _⟩ := power_scalar (f := incl π D) hg eg k
  have H := with_coeff hr w
  rw [← Nat.sub_add_cancel hk, pow_add, mul_smul]
  exact Submodule.smul_mem _ _ ⟨_, H⟩

variable {n : ℕ} {H : X.Line}

private theorem section_mem (h : SNC π D) (x : X) :
    boundarySection D x ∈ (boundaryIdeal D).stalk x := by
  rw [(cuts_boundary h.nc.isCartier).stalk x, Ideal.mem_span_singleton]

/-- Multiplication by the canonical section of the reduced Cartier boundary to order `ℓ`. -/
def boundaryMul (h : SNC π D) (H : X.Line) (ℓ : ℕ) :
    (H / boundaryLine D ^ ℓ).toMod.Hom H.toMod where
  stalk x := (show X.𝒪 x from boundarySection D x) ^ ℓ •
    (LinearMap.id : Module.End (X.𝒪 x) (X.𝒪 x))
  good := by
    refine Sheets.map_of_regAt fun x u hu ↦ ?_
    have hr := (((cuts_boundary h.nc.isCartier).pow ℓ).reg x).mul (LineBundle.toMod_regAt.mp hu)
    rw [mul_comm (boundaryLine D ^ ℓ), div_mul_cancel] at hr
    exact LineBundle.toMod_regAt.mpr hr

private theorem kernel_torsionFree (θ : M.Hom N) (hM : M.VB) (hK : K.VB) (x : X) :
    Module.IsTorsionFree (X.𝒪 x) ((θ.ker.mod.tensor K) x) := by
  let := ((hM.tensor hK) x).free
  exact Function.Injective.moduleIsTorsionFree ((θ.ker.subtype.tensor (.id K)) x)
    (kerTensor_inj θ hK x) (map_smul _)

private theorem section_regular (h : SNC π D) (x : X) (k : ℕ) :
    IsRegular ((show X.𝒪 x from boundarySection D x) ^ k) := by
  have hc := h.nc.isCartier
  exact (isRegular_iff_mem_nonZeroDivisors.mpr ((cuts_boundary hc).regular hc x)).pow k

private theorem kernel_injective (h : SNCN π D n) (θ : M.Hom N) (hM : M.VB) (k : ℕ) (x : X) :
    Function.Injective (((ModSh.Hom.id θ.ker.mod).tensor (powerMap (incl π D) k)) x) := by
  let := kernel_torsionFree θ hM (power_vb h.dim.cot.vb k) x
  obtain ⟨g, hg, eg⟩ := clear_one h.snc (section_mem h.snc x)
  obtain ⟨r, _, er⟩ := power_scalar (f := incl π D) hg eg k
  intro a b he
  apply (section_regular h.snc x k).smul_right_inj.mp
  exact (with_coeff er a).symm.trans ((congrArg
    (TensorProduct.map (LinearMap.id : Module.End (X.𝒪 x) (θ.ker.mod x)) r) he).trans
    (with_coeff er b))

/-- Global lift for the outgoing-kernel factor of `Chain.last_factor`. The local lifts glue
by injectivity on the ordinary side. Only the ambient Hodge piece is assumed locally free. -/
theorem clear_kernel (h : SNCN π D n) (θ : M.Hom N) (hM : M.VB) (hk : k ≤ ℓ)
    (v : H.toMod.Hom (θ.ker.mod.tensor (power (logCotangent π D) k))) :
    ∃ u : (H / boundaryLine D ^ ℓ).toMod.Hom (θ.ker.mod.tensor (power (cotangent π) k)),
      ((ModSh.Hom.id θ.ker.mod).tensor (powerMap (incl π D) k)).comp u =
        v.comp (boundaryMul h.snc H ℓ) ∧ (v ≠ 0 → u ≠ 0) := by
  let j := (ModSh.Hom.id θ.ker.mod).tensor (powerMap (incl π D) k)
  let b := j.codRestrict j.range (fun _ y ↦ ⟨y, rfl⟩)
  let e := ModSh.Equiv.ofBijective b (fun x ↦ ⟨fun _ _ he ↦
    kernel_injective h θ hM k x (congrArg Subtype.val he), by
      rintro ⟨_, y, rfl⟩; exact ⟨y, rfl⟩⟩)
  let w := v.comp (boundaryMul h.snc H ℓ)
  have hw (x : X) (a : X.𝒪 x) : w x a ∈ j.range x := by
    change v x ((show X.𝒪 x from boundarySection D x) ^ ℓ • a) ∈ j.range x
    rw [map_smul]
    exact clear_tensor h.snc (section_mem h.snc x) hk (v x a)
  let u := e.symm.toHom.comp (w.codRestrict j.range hw)
  have he (x : X) (a : X.𝒪 x) : j x (u x a) =
      (show X.𝒪 x from boundarySection D x) ^ ℓ • v x a := by
    exact (congrArg Subtype.val ((e x).apply_symm_apply ⟨w x a, hw x a⟩)).trans
      (map_smul (v x) _ a)
  refine ⟨u, ?_, ?_⟩
  · exact ModSh.Hom.ext (funext fun x ↦ LinearMap.ext fun a ↦
      congrArg Subtype.val ((e x).apply_symm_apply ⟨w x a, hw x a⟩))
  · intro hv hz
    apply hv
    apply ModSh.Hom.ext
    funext x
    apply LinearMap.ext
    intro a
    let := kernel_torsionFree θ hM (power_vb h.logCot.vb k) x
    apply (section_regular h.snc x ℓ).smul_right_inj.mp
    refine (he x a).symm.trans ?_
    rw [hz]
    change j x 0 = (show X.𝒪 x from boundarySection D x) ^ ℓ •
      (0 : (θ.ker.mod.tensor (power (logCotangent π D) k)) x)
    rw [map_zero, smul_zero]

end SymBoundary

#print axioms SymBoundary.clear_one
#print axioms SymBoundary.clear_symmetric
#print axioms SymBoundary.clear_ideal
#print axioms SymBoundary.clear_symmetric_with
#print axioms SymBoundary.clear_tensor
#print axioms SymBoundary.clear_kernel
end Positive.Active.Deng
