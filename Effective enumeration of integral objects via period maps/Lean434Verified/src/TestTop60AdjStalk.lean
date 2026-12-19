import TestTop60AdjDet
import OAI.NumberTheory.Transcendence.Geo.ModSh.Pull

/-! Algebraic closed-stratum adjunction. The order of the normal labels is
fixed once and for all, but no chosen chart occurs in the defining property. -/
noncomputable section
namespace Q478.Top60.Adj
open Function Module OAI.NumberTheory.Transcendence AlgebraicGeometry.Scheme.IdealSheafData
open scoped nonZeroDivisors
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {A B M N : Type} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
    {I : Type} {n d : ℕ} {P : Prelog.{0,0} A} {Q : Prelog.{0,0} B}

lemma generator_bc (f : A →+* B) {x : M} {y : N}
    (hx : Bijective (fun a : A ↦ a • x)) (hy : Bijective (fun b : B ↦ b • y)) :
    ∃ R : M →ₛₗ[f] N, IsBC f R ∧ R x = y := by
  let h := LinearEquiv.ofBijective (LinearMap.toSpanSingleton A M x) hx
  let k := LinearMap.toSpanSingleton B N y
  have h1 : h 1 = x := one_smul A x
  refine ⟨k.comp (f.toSemilinearMap.comp h.symm.toLinearMap),
    ((IsBC.iff_bijective_id k).mpr hy).comp ((IsBC.ringHom f).comp
      ((IsBC.iff_bijective_id h.symm.toLinearMap).mpr h.symm.bijective)), ?_⟩
  change f (h.symm x) • y = y
  rw [← h1, h.symm_apply_apply, map_one, one_smul]

lemma generator_unit {x : M} (hx : Bijective (fun a : A ↦ a • x))
    {r : A} (hr : IsUnit r) : Bijective (fun a : A ↦ a • r • x) := by
  simp only [smul_smul]
  simp_rw [mul_comm _ r]
  exact hx.comp (hr.smul_bijective (β := A))

def symbol (D : Diff P) (e : (I ⊕ Fin n) ≃ Fin d) (t : I → A) (s : Fin n → A) :=
  D.wedge d (Sum.elim (D.dx ∘ t) (D.dx ∘ s) ∘ e.symm)

def tangent (E : Diff Q) (f : A →+* B) (s : Fin n → A) := E.wedge n (E.dx ∘ f ∘ s)

lemma symbol_generator (D : Diff P) (e : (I ⊕ Fin n) ≃ Fin d)
    (t : I → A) (s : Fin n → A) (b : Basis (I ⊕ Fin n) A D.Omega)
    (hb : ∀ j, b j = D.dx (Sum.elim t s j)) :
    Bijective (fun a : A ↦ a • symbol D e t s) := by
  have he : ⇑(b.reindex e) = Sum.elim (D.dx ∘ t) (D.dx ∘ s) ∘ e.symm := by
    funext i
    rw [Basis.reindex_apply, hb, Function.comp_apply]
    cases e.symm i <;> rfl
  have h := top_generator D (b.reindex e)
  rw [he] at h
  exact h

variable [Fintype I]

/-- `a` cuts out the product of the labelled Cartier ideals in a frame of
its line. If `a = r * ∏ t`, then `r` is the frame coefficient of `1 / ∏ t`.
The formula tests *all* lifts of *all* tangent functions, even dependent ones. -/
def Formula (D : Diff P) (E : Diff Q) (f : A →+* B) (e : (I ⊕ Fin n) ≃ Fin d)
    (J : I → Ideal A) (a : A) (R : D.cdga.Piece ↑d →ₛₗ[f] E.cdga.Piece ↑n) : Prop :=
  ∀ (t : I → A), (∀ j, J j = Ideal.span {t j}) → ∀ (r : A), r * ∏ j, t j = a →
    ∀ y : Fin n → A, R (r • symbol D e t y) = tangent E f y

/-- Base change, existence and uniqueness, over arbitrary commutative rings.
There is no reducedness or domain assumption on the quotient. -/
theorem stalk_adjunction (D : Diff P) (E : Diff Q) (f : A →+* B)
    (p : D.Omega →ₛₗ[f] E.Omega) (hp : ∀ x, p (D.dx x) = E.dx (f x))
    (e : (I ⊕ Fin n) ≃ Fin d) (J : I → Ideal A) (a : A)
    (t : I → A) (s : Fin n → A) (ht : ∀ j, J j = Ideal.span {t j})
    (reg : ∀ j, t j ∈ A⁰) (hz : ∀ j, f (t j) = 0) (ha : Ideal.span {∏ j, t j} = Ideal.span {a})
    (b : Basis (I ⊕ Fin n) A D.Omega) (hb : ∀ j, b j = D.dx (Sum.elim t s j))
    (c : Basis (Fin n) B E.Omega) (hc : ∀ k, c k = E.dx (f (s k))) :
    ∃! R : D.cdga.Piece ↑d →ₛₗ[f] E.cdga.Piece ↑n, IsBC f R ∧ Formula D E f e J a R := by
  classical
  have ht0 : (∏ j, t j) ∈ A⁰ := prod_mem fun j _ ↦ reg j
  obtain ⟨r,hr,er⟩ := exists_unit_of_span_eq ht0 ha
  have hgen := generator_unit (symbol_generator D e t s b hb) hr
  have htan : Bijective (fun u : B ↦ u • tangent E f s) := by
    have h := top_generator E c
    rw [show ⇑c = E.dx ∘ f ∘ s from funext hc] at h
    exact h
  obtain ⟨R,hR,he⟩ := generator_bc f hgen htan
  refine ⟨R, ⟨hR, ?_⟩, ?_⟩
  · intro t' ht' r' er' y
    choose u _ hu using fun j ↦ exists_unit_of_span_eq (reg j) ((ht j).symm.trans (ht' j))
    have eq : r' * ∏ j, u j = r := by
      apply (mul_cancel_right_mem_nonZeroDivisors ht0).mp
      rw [mul_assoc, ← Finset.prod_mul_distrib, er]
      simpa only [hu] using (show r' * ∏ j, u j * t j = a by simp only [hu, er'])
    have hl (j) : p (b (.inl j)) = 0 := by simp [hb, hp, hz]
    have hright (k) : p (b (.inr k)) = c k := by simp [hb, hp, hc]
    have hdet := block_det f p b c hl hright t u hz (D.dx ∘ t') (D.dx ∘ u)
      (by intro j; simp only [Function.comp_apply, ← hu j, D.dx_mul, hb, Sum.elim_inl]) (D.dx ∘ y)
    have hsym : symbol D e t s = D.wedge d (b ∘ e.symm) := by
      unfold symbol
      congr 1
      funext k
      simp only [Function.comp_apply, hb]
      cases e.symm k <;> rfl
    have hpy : p ∘ D.dx ∘ y = E.dx ∘ f ∘ y := funext fun k ↦ hp (y k)
    rw [hpy] at hdet
    unfold symbol
    rw [oriented_det e b, ← hsym, map_smulₛₗ, map_smulₛₗ, hdet, ← smul_smul, smul_smul,
      ← map_mul, eq, smul_comm, ← map_smulₛₗ, he]
    unfold tangent
    rw [alt_det c (E.wedge n) (E.dx ∘ f ∘ y), show ⇑c = E.dx ∘ f ∘ s from funext hc]
  · rintro R' ⟨_,h'⟩
    apply LinearMap.ext
    intro v
    obtain ⟨l,rfl⟩ := hgen.surjective v
    rw [map_smulₛₗ R' l, map_smulₛₗ R l, h' t ht r er s, he]

end Q478.Top60.Adj
