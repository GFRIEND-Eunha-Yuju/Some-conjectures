import TestEtale53Diagonal
import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.RingTheory.Unramified.Finite

/-! # A topologically open diagonal over a normal domain

Recover a genuine separability element without assuming flatness. The
characteristic function of the open-and-closed diagonal a priori separates
only geometric points. Its expansion into pure tensors gives a dual frame
for the *integral* trace. The two frame equations then imply the tensor
identity, before discarding any nilpotents.
-/
noncomputable section
open Module nonZeroDivisors
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Positive.TheoremSix.Etale53
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]

private theorem frame {J : Type} [Fintype J] [Algebra.EssFiniteType R S]
    (x y : J → S) (t : S →ₗ[R] R)
    (h : ∀ b, ∑ j, t (y j * b) • x j = b) (k : ∀ b, ∑ j, t (x j * b) • y j = b)
    (o : ∑ j, x j * y j = 1) : Module.Projective R S ∧ Algebra.FormallyUnramified R S := by
  classical
  constructor
  · let i : S →ₗ[R] (J → R) := LinearMap.pi fun j ↦ t.comp (LinearMap.mul R S (y j))
    let s : (J → R) →ₗ[R] S := ∑ j, (LinearMap.proj j).smulRight (x j)
    refine Module.Projective.of_split i s ?_
    ext b
    simp only [s,i,LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smulRight_apply,
      LinearMap.proj_apply,LinearMap.pi_apply,LinearMap.id_apply]
    exact h b
  apply Algebra.FormallyUnramified.iff_exists_tensorProduct.mpr
  refine ⟨∑ j, x j ⊗ₜ[R] y j,fun z ↦ ?_,by simpa using o⟩
  rw [sub_mul,sub_eq_zero,Finset.mul_sum,Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  calc
    _ = ∑ i, ∑ j, x i ⊗ₜ[R] (t (y i * (z * x j)) • y j) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← TensorProduct.tmul_sum]
      congr 1
      conv_lhs => rw [← k (z * y i)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show x j * (z * y i) = y i * (z * x j) by ac_rfl]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [← TensorProduct.smul_tmul,← TensorProduct.sum_tmul,h]

private theorem coeff {E : Type} [Field E] [Algebra R E]
    {d : S ⊗[R] S} (hd : IsIdempotentElem d)
    (hd' : PrimeSpectrum.zeroLocus (KaehlerDifferential.ideal R S : Set (S ⊗[R] S)) =
      PrimeSpectrum.basicOpen d) (f g : S →ₐ[R] E) [Decidable (f = g)] :
    Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _) d = if f = g then 1 else 0 := by
  let v := Algebra.TensorProduct.lift f g (fun _ _ ↦ Commute.all _ _)
  let q : PrimeSpectrum (S ⊗[R] S) := ⟨RingHom.ker v.toRingHom,RingHom.ker_isPrime _⟩
  have hdq : v d ≠ 0 ↔ KaehlerDifferential.ideal R S ≤ RingHom.ker v.toRingHom := by
    have w := Set.ext_iff.mp hd' q
    exact w.symm
  have iff' : v d ≠ 0 ↔ f = g := by
    rw [hdq,← KaehlerDifferential.span_range_eq_ideal,Ideal.span_le,Set.range_subset_iff]
    simp only [SetLike.mem_coe,RingHom.mem_ker,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,
      map_sub,v,Algebra.TensorProduct.lift_tmul,map_one,one_mul,mul_one,sub_eq_zero]
    constructor
    · exact fun h ↦ AlgHom.ext fun b ↦ (h b).symm
    · rintro rfl b; rfl
  change v d = _
  split
  · next h => exact mul_left_cancel₀ (iff'.mpr h) ((hd.map v).eq.trans (mul_one _).symm)
  · next h => exact not_ne_iff.mp (mt iff'.mp h)

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable [IsDomain R] [IsIntegrallyClosed R] [IsDomain S] [IsIntegrallyClosed S]
    [Module.Finite R S] [Module.IsTorsionFree R S] [CharZero R]

/-- Finite extensions of characteristic-zero normal domains: the Zariski
support of the diagonal being open forces projectivity and unramifiedness. -/
theorem trace_diagonal (ho : IsOpen (PrimeSpectrum.zeroLocus
    (KaehlerDifferential.ideal R S : Set (S ⊗[R] S)))) :
    Module.Projective R S ∧ Algebra.FormallyUnramified R S := by
  classical
  obtain ⟨d,hd,hd'⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen
    ⟨PrimeSpectrum.isClosed_zeroLocus _,ho⟩
  obtain ⟨u,hu⟩ := TensorProduct.exists_finset d
  let x (j : ↥u) := j.val.1
  let y (j : ↥u) := j.val.2
  have du : d = ∑ j, x j ⊗ₜ[R] y j := by rw [hu]; exact (Finset.sum_attach _ _).symm
  let K := FractionRing R
  let L := FractionRing S
  let E := AlgebraicClosure K
  have : IsIntegralClosure S R L := IsIntegralClosure.of_isIntegrallyClosed _ _ _
  have : Algebra.IsAlgebraic K L := isAlgebraic_of_isFractionRing R S ..
  have : IsLocalization (Algebra.algebraMapSubmonoid S R⁰) L :=
    IsIntegralClosure.isLocalization _ K _ _
  have : FiniteDimensional K L := .of_isLocalization R S R⁰
  let emb (σ : L →ₐ[K] E) : S →ₐ[R] E :=
    (σ.restrictScalars R).comp (IsScalarTower.toAlgHom R S L)
  have inj : Function.Injective emb := by
    intro σ τ he
    have e : σ.toRingHom = τ.toRingHom := by
      apply IsLocalization.ringHom_ext S⁰
      exact RingHom.ext fun b ↦ DFunLike.congr_fun he b
    exact AlgHom.ext fun b ↦ DFunLike.congr_fun e b
  let f : L →ₐ[K] E := IsAlgClosed.lift
  have fi : Function.Injective (emb f) := f.injective.comp (IsFractionRing.injective S L)
  have eval (σ τ : L →ₐ[K] E) : ∑ j, emb σ (x j) * emb τ (y j) = if σ = τ then 1 else 0 := by
    have h := coeff hd hd' (emb σ) (emb τ)
    simpa only [du,map_sum,Algebra.TensorProduct.lift_tmul,inj.eq_iff] using h
  have tr (b : S) : algebraMap R E (Algebra.intTrace R S b) = ∑ σ, emb σ b := by
    rw [IsScalarTower.algebraMap_apply R K E,Algebra.algebraMap_intTrace_fractionRing]
    exact trace_eq_sum_embeddings (K := K) (L := L) (E := E)
  apply frame x y (Algebra.intTrace R S)
  · intro b
    apply fi
    rw [map_sum]
    simp only [AlgHom.commutes,Algebra.smul_def,tr,map_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ σ, (∑ j, emb f (x j) * emb σ (y j)) * emb σ b := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ac_rfl
      _ = _ := by
        conv_lhs => arg 2; ext σ; rw [eval]
        simp
  · intro b
    apply fi
    rw [map_sum]
    simp only [AlgHom.commutes,Algebra.smul_def,tr,map_mul]
    conv_lhs => arg 2; ext j; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    calc
      _ = ∑ σ, (∑ j, emb σ (x j) * emb f (y j)) * emb σ b := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ac_rfl
      _ = _ := by
        conv_lhs => arg 2; ext σ; rw [eval]
        simp
  · apply fi
    simpa only [map_sum,map_mul,map_one,ite_true] using (eval f f)

#print axioms trace_diagonal
end Positive.TheoremSix.Etale53
