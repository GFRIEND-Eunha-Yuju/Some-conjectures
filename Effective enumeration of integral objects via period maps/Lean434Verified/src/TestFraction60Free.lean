import TestPrincipal58Local
import TestPrincipal58Etale
import TestWall58Obstruction

/-! A global rational section trivializing the order sheaf near a given point.
This criterion is additive, pulls back under finite étale maps and implies
actual generation in the ModSh sense, not just effectivity of a divisor. -/
noncomputable section
namespace Q478.Fraction60
open AlgebraicGeometry CategoryTheory Set OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open Q478.Wall58 Q478.Principal58 OAI.NumberTheory.Vojta.Geometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {V : ComplexVariety} {D C : WeilDivisor V.scheme}

def FreeDiv (V : ComplexVariety) (L : WeilDivisor V.scheme) : Prop :=
  ∀ x : V.scheme, ∃ U : V.scheme.Opens, x ∈ U ∧ ∃ v : V.scheme.functionFieldˣ,
    (∀ E : PrimeDivisor V.scheme, 0 ≤ V.scheme.ord v.val E.1 + L E) ∧
    ∀ E : PrimeDivisor V.scheme, E.1 ∈ U → V.scheme.ord v.val E.1 + L E = 0

theorem FreeDiv.add (hd : FreeDiv V D) (hc : FreeDiv V C) : FreeDiv V (D + C) := by
  intro x
  obtain ⟨U,hx,v,hv,ev⟩ := hd x
  obtain ⟨W,hy,w,hw,ew⟩ := hc x
  refine ⟨U ⊓ W,⟨hx,hy⟩,v*w,?_,?_⟩
  · intro E
    rw [Units.val_mul, V.scheme.ord_mul v.ne_zero w.ne_zero, Finsupp.add_apply, add_add_add_comm]
    exact add_nonneg (hv E) (hw E)
  · intro E he
    rw [Units.val_mul, V.scheme.ord_mul v.ne_zero w.ne_zero, Finsupp.add_apply, add_add_add_comm,
      ev E he.1, ew E he.2, add_zero]

theorem FreeDiv.nsmul (hd : FreeDiv V D) (k : ℕ) : FreeDiv V (k • D) := by
  intro x
  obtain ⟨U,hx,v,hv,ev⟩ := hd x
  refine ⟨U,hx,v^k,?_,?_⟩
  · intro E
    rw [Units.val_pow_eq_pow_val, ord_pow _ _ v.ne_zero, Finsupp.smul_apply, nsmul_eq_mul, ← mul_add]
    exact mul_nonneg (Int.natCast_nonneg _) (hv E)
  · intro E he
    rw [Units.val_pow_eq_pow_val, ord_pow _ _ v.ne_zero, Finsupp.smul_apply, nsmul_eq_mul, ← mul_add,
      ev E he, mul_zero]

theorem FreeDiv.cover (hd : FreeDiv V D) (hn : V.IsNormal) (W : ComplexVariety)
    (hw : W.IsNormal) (p : W.scheme ⟶ V.scheme) [IsFinite p] [Etale p] : FreeDiv W (lift p D) := by
  have := dominant p
  intro x
  obtain ⟨U,hx,v,hv,ev⟩ := hd (p x)
  refine ⟨p ⁻¹ᵁ U,hx,Units.map (functionFieldPullback p).toMonoidHom v,?_,?_⟩
  · intro F
    change 0 ≤ W.scheme.ord (functionFieldPullback p v.val) F.1 + D (down p F)
    rw [ord_etale hn hw p F _ v.ne_zero]
    exact hv (down p F)
  · intro F he
    change W.scheme.ord (functionFieldPullback p v.val) F.1 + D (down p F) = 0
    rw [ord_etale hn hw p F _ v.ne_zero]
    exact ev (down p F) he

theorem FreeDiv.equations (hd : FreeDiv V D) : HasEquations V D := by
  intro x
  obtain ⟨U,hx,v,_,ev⟩ := hd x
  refine ⟨U,hx,v⁻¹,fun E he ↦ ?_⟩
  rw [Units.val_inv_eq_inv_val]
  rw [ord_inv _ _ v.ne_zero]
  exact neg_eq_iff_add_eq_zero.mpr (ev E he)

theorem FreeDiv.generated (hd : FreeDiv V D) (hn : V.IsNormal) : (divMod V hn D).Generated := by
  intro x _
  obtain ⟨U,hx,v,hv,ev⟩ := hd x
  have he (E : PrimeDivisor V.scheme) (hE : E.1 ∈ U) : V.scheme.ord (v⁻¹).val E.1 = D E := by
    rw [Units.val_inv_eq_inv_val]
    rw [ord_inv _ _ v.ne_zero]
    exact neg_eq_iff_add_eq_zero.mpr (ev E hE)
  have hall := (mem_all_iff V hn D v.val).mpr (Or.inr hv)
  let s : (divMod V hn D).Raw := fun z ↦ ⟨v.val,hall z⟩
  have reg : (divMod V hn D).RegOn Set.univ s := fun z _ ↦ (const_global V.scheme v.val).regAt z
  have basis := local_basis V hn D U v⁻¹ he x hx (s x) (by rw [Units.val_inv_eq_inv_val,inv_inv])
  apply top_unique
  intro w _
  obtain ⟨b,hb⟩ := basis.2 w
  change b • s x = w at hb
  rw [← hb]
  exact Submodule.smul_mem _ b (Submodule.subset_span ⟨s,reg,rfl⟩)

/-- The point ideal is the actual source of the global generators of O(-M). -/
theorem free_point {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme)) {M : WeilDivisor Y.variety.scheme}
    (hc : ((pointIdeal x hx).comap Y.morphism).IsCartier)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) : FreeDiv Y.variety (-M) := by
  intro y
  obtain ⟨s,U,hs,hxs,hy,_,ord⟩ := local_equation Y x hx hc hm y
  let a := Y.variety.scheme.germToFunctionField ⊤ (Y.morphism.appTop s)
  have ha : a ≠ 0 := (map_ne_zero_iff _ (Y.variety.scheme.germToFunctionField_injective _)).mpr
    (pull_nonzero Y.morphism s hs)
  refine ⟨U,hy,Units.mk0 a ha,?_,?_⟩
  · intro E
    rw [Finsupp.neg_apply, ← sub_eq_add_neg]
    exact sub_nonneg.mpr ((hm E).2 ⟨s,hs,hxs,rfl⟩)
  · intro E he
    rw [Finsupp.neg_apply]
    exact (congrArg (· + -M E) (ord E he)).trans (add_neg_cancel _)

#print axioms FreeDiv.generated
#print axioms FreeDiv.cover
#print axioms free_point
end Q478.Fraction60
