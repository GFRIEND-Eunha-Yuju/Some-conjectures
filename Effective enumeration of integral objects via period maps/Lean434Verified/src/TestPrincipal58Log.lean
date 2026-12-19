import TestPrincipal58Orders

/-! Multiplicities on the supplied log boundary.  The boundary need not be
minimal: a component away from the point occurs with exponent zero. -/
noncomputable section
namespace Q478.Principal58
open AlgebraicGeometry CategoryTheory Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Discrepancy56 Q478.Vanish57
open scoped ENat
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 500000

variable {X : ComplexVariety} [IsAffine X.scheme] (Y : BirationalModel X)
    (x : X.scheme) (hx : IsClosed ({x} : Set X.scheme))

/-- No truncation ambiguity: the colength is finite, and the minimum is
nonnegative and is positive exactly over the point. -/
theorem multiplicity (hc : ((pointIdeal x hx).comap Y.morphism).IsCartier) {E : PrimeDivisor Y.variety.scheme} {m : ℤ}
    (hm : IsLeast (ordersAt Y.morphism x E) m) :
    0 ≤ m ∧ (m.toNat : ℕ∞) = ((pointIdeal x hx).comap Y.morphism).colength E.1 ∧ (0 < m ↔ Y.morphism E.1 = x) := by
  have he := hm.unique (point_order Y.variety Y.morphism x hx hc E)
  have hn : 0 ≤ m := he.symm ▸ Int.natCast_nonneg _
  have en : (m.toNat : ℕ∞) = ((pointIdeal x hx).comap Y.morphism).colength E.1 := by
    rw [he, Int.toNat_natCast, ENat.natCast_toNat (hc.colength_lt_top E.2).ne]
  refine ⟨hn,en,?_⟩
  rw [← over_point x hx Y.morphism E.1, ← colength_pos, ← en, Nat.cast_pos]
  omega

variable {M : WeilDivisor Y.variety.scheme}

/-- Arbitrary *fixed* boundary, e.g. the one returned by `log_support`.
Knowing that all other prime coefficients vanish suffices: the Cartier
condition excludes any residual higher-codimension contribution. -/
theorem boundary_product (hc : ((pointIdeal x hx).comap Y.morphism).IsCartier)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E))
    {ι : Type} [Fintype ι] {V : ι → Y.variety.scheme.IdealSheafData}
    (snc : Y.variety.structural.SNC V)
    (ir : ∀ i, IsIrreducible ((V i).support : Set Y.variety.scheme))
    (off : ∀ E : PrimeDivisor Y.variety.scheme, (∀ i, E.1 ∉ (V i).support) → M E = 0) :
    ∃ e : ι → PrimeDivisor Y.variety.scheme, Function.Injective e ∧
      (∀ i, IsGenericPoint (e i).1 ((V i).support : Set Y.variety.scheme)) ∧
      ((pointIdeal x hx).comap Y.morphism) = ∏ i, V i ^ (M (e i)).toNat ∧
      ∀ u : ι → ℕ, ((pointIdeal x hx).comap Y.morphism) = ∏ i, V i ^ u i ↔ ∀ i, (u i : ℤ) = M (e i) := by
  have mult (E) := multiplicity Y x hx hc (hm E)
  have hs : (((pointIdeal x hx).comap Y.morphism).support : Set Y.variety.scheme) ⊆ ⋃ i, ((V i).support : Set Y.variety.scheme) := by
    intro z hz
    obtain ⟨y, hzy, hy⟩ := exists_maximal_ge hz
    let E : PrimeDivisor Y.variety.scheme := ⟨y,hc.coheight hy⟩
    have pos := (mult E).2.2.mpr ((over_point x hx Y.morphism y).mp hy.1)
    have hit : ∃ i, y ∈ (V i).support := by
      by_contra! h
      exact pos.ne' (off E h)
    obtain ⟨i,hi⟩ := hit
    exact mem_iUnion.mpr ⟨i, (show y ⤳ z from hzy).mem_closed (V i).support.isClosed hi⟩
  have labels := snc.cartierLabels ir
  let e : ι → PrimeDivisor Y.variety.scheme := fun i ↦ ⟨(ir i).genericPoint, labels.coheight i⟩
  have eq (u : ι → ℕ) : ((pointIdeal x hx).comap Y.morphism) = ∏ i, V i ^ u i ↔ ∀ i, (u i : ℤ) = M (e i) := by
    rw [labels.eq_prod_pow_iff u hc hs]
    apply forall_congr'
    intro i
    change (u i : ℕ∞) = ((pointIdeal x hx).comap Y.morphism).colength (e i).1 ↔ _
    rw [← (mult (e i)).2.1, Nat.cast_inj, ← Int.ofNat_inj, Int.toNat_of_nonneg (mult (e i)).1]
  exact ⟨e,fun _ _ h ↦ labels.injective (congrArg Subtype.val h), labels.generic,
    (eq _).mpr (fun i ↦ Int.toNat_of_nonneg (mult (e i)).1), eq⟩

/-- The original `LogPoint` witnesses, now with the actual powers prescribed
by the original `M`, keeping the exceptional-locus control outside them. -/
theorem log_multiplicities (h : LogPoint Y x hx)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E)) :
    ∃ (n : ℕ) (V : Fin n → Y.variety.scheme.IdealSheafData)
      (e : Fin n → PrimeDivisor Y.variety.scheme),
      Y.variety.structural.SNC V ∧ (∀ i, IsIrreducible ((V i).support : Set Y.variety.scheme)) ∧
      Function.Injective e ∧ (∀ i, IsGenericPoint (e i).1 ((V i).support : Set Y.variety.scheme)) ∧
      ((pointIdeal x hx).comap Y.morphism) = ∏ i, V i ^ (M (e i)).toNat ∧
      (∀ u : Fin n → ℕ, ((pointIdeal x hx).comap Y.morphism) = ∏ i, V i ^ u i ↔ ∀ i, (u i : ℤ) = M (e i)) ∧
      ∀ E : PrimeDivisor Y.variety.scheme, (∀ i, E.1 ∉ (V i).support) →
        Order.coheight (Y.morphism E.1) = 1 ∧ Y.morphism E.1 ≠ x ∧ M E = 0 := by
  obtain ⟨hc,n,V,snc,ir,off⟩ := h
  have zero (E : PrimeDivisor Y.variety.scheme) (hE : ∀ i, E.1 ∉ (V i).support) : M E = 0 := by
    have he := multiplicity Y x hx hc (hm E)
    exact le_antisymm (le_of_not_gt (mt he.2.2.mp (off E hE).2)) he.1
  obtain ⟨e, inj, gen, prod, eq⟩ := boundary_product Y x hx hc hm snc ir zero
  exact ⟨n,V,e,snc,ir,inj,gen,prod,eq,fun E hE ↦ ⟨(off E hE).1,(off E hE).2,zero E hE⟩⟩

#print axioms multiplicity
#print axioms boundary_product
#print axioms log_multiplicities
end Q478.Principal58
