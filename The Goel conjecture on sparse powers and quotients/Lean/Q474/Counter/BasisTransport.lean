import Q474.Counter.Recurrence
import Q474.Arithmetic.LaurentKernel
import Q474.Arithmetic.Evaluation
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! Pass from the generated subgroup of the powered roots to an integral
basis, preserving the Laurent form, squarefreeness and all evaluations. -/

open Q474.Arithmetic
open scoped Classical
namespace Q474.Counter

variable {K Γ ι : Type} [Field K] [CommGroup Γ] [Fintype ι]

theorem independent_of_injective (g : ι → K) (χ : Multiplicative (ι → ℤ) →* K)
    (hχ : ∀ b, χ b = ∏ i, g i ^ b.toAdd i) (hi : Function.Injective χ)
    (a : ι → ℤ) (ha : a ≠ 0) :
    Function.Injective (fun m : ℕ => (∏ i, g i ^ a i) ^ m) := by
  intro s t he
  have h : (Multiplicative.ofAdd a) ^ s = (Multiplicative.ofAdd a) ^ t := by
    apply hi
    rw [map_pow, map_pow, hχ]
    exact he
  have he' : s • a = t • a := congrArg Multiplicative.toAdd h
  by_contra hst
  apply ha
  funext i
  have hv := congrFun he' i
  rw [Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hv
  exact (mul_eq_zero.mp (show ((s : ℤ) - t) * a i = 0 by rw [sub_mul, hv, sub_self])).resolve_left
    (by omega)

set_option maxHeartbeats 1000000 in
theorem transport_form (B : Module.Basis ι ℤ (Additive Γ))
    (ρ : Γ →* Kˣ) (hi : Function.Injective ρ)
    (F : AddMonoidAlgebra K (Additive Γ)) (hs : Squarefree F)
    (hc : 1 < F.coeff.support.card) :
    ∃ (g : ι → K) (χ : Multiplicative (ι → ℤ) →* K)
      (P : MonoidAlgebra K (Multiplicative (ι → ℤ))),
      (∀ i, g i ≠ 0) ∧ (∀ b, χ b = ∏ i, g i ^ b.toAdd i) ∧ Function.Injective χ ∧
      Squarefree P ∧ 1 < P.coeff.support.card ∧
      ∀ m, orbitEval (RingHom.id K) χ m P = rootEval ρ m F := by
  let g := fun i => (ρ (B i).toMul : K)
  let χ := (Units.coeHom K).comp
    (ρ.comp (AddMonoidHom.toMultiplicativeLeft B.equivFun.symm.toAddMonoidHom))
  let e := (AddMonoidAlgebra.mapDomainRingEquiv K B.equivFun.toAddEquiv).trans
    (AddMonoidAlgebra.toMultiplicative K (ι → ℤ))
  let t := fun a => Multiplicative.ofAdd (B.equivFun a)
  have ht : Function.Injective t := Multiplicative.ofAdd.injective.comp B.equivFun.injective
  have hχ (a : Additive Γ) : χ (t a) = (ρ a.toMul : K) := by
    change (ρ (B.equivFun.symm (B.equivFun a)).toMul : K) = _
    rw [B.equivFun.symm_apply_apply]
  have he (a : Additive Γ) (c : K) :
      e (AddMonoidAlgebra.single a c) = MonoidAlgebra.single (t a) c := by
    simp only [e, RingEquiv.trans_apply, AddMonoidAlgebra.mapDomainRingEquiv_single,
      AddMonoidAlgebra.toMultiplicative_single]
    rfl
  refine ⟨g, χ, e F, fun i => (ρ (B i).toMul).ne_zero, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    obtain ⟨a,ha⟩ := B.equivFun.surjective b.toAdd
    have hb : t a = b := congrArg Multiplicative.ofAdd ha
    rw [← hb, hχ]
    have h := congrArg ρ (laurentBasis_product B a.toMul)
    rw [map_prod] at h
    simp only [map_zpow] at h
    have h' := congrArg (fun x : Kˣ => (x : K)) h
    simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val] at h'
    exact h'.symm
  · intro a b h
    apply Multiplicative.toAdd.injective
    apply B.equivFun.symm.injective
    apply Additive.toMul.injective
    apply hi
    exact Units.ext h
  · intro p hp
    have h := map_dvd e.symm hp
    rw [map_mul, e.symm_apply_apply] at h
    simpa only [e.apply_symm_apply] using (hs _ h).map e
  · have hcoeff (x : Additive Γ) (P : AddMonoidAlgebra K (Additive Γ)) :
        (e P).coeff (t x) = P.coeff x := by
      induction P using AddMonoidAlgebra.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, MonoidAlgebra.coeff_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
      | single y c =>
        simp only [he, MonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single,
          Finsupp.single_apply, ht.eq_iff]
    obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp hc
    refine Finset.one_lt_card.mpr ⟨t x, ?_, t y, ?_, ht.ne hne⟩
    · rwa [Finsupp.mem_support_iff, hcoeff, ← Finsupp.mem_support_iff]
    · rwa [Finsupp.mem_support_iff, hcoeff, ← Finsupp.mem_support_iff]
  · intro m
    clear hc hs
    induction F using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | single a c => rw [he,orbitEval_single,rootEval_single,hχ,RingHom.id_apply]

end Q474.Counter
