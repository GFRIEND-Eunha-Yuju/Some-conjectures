import TestFraction60Cover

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
open scoped ENat

variable {X : ComplexVariety} [IsAffine X.scheme]

/-- A first jump on the given model. The input form, Cartier proof, point,
SNC labels and *all* integer divisors are parameters, not hidden choices. -/
structure First (hX : X.IsNormal) (Y : BirationalModel X) (x : X.scheme)
    (hx : IsClosed ({x} : Set X.scheme)) (d : ℕ) (ω : RationalTopForms X d)
    (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0))
    (KY M : WeilDivisor Y.variety.scheme) (t c : ℚ) {n : ℕ}
    (T : Fin n → Y.variety.scheme.IdealSheafData)
    (Bt Lt Bc Lc : WeilDivisor Y.variety.scheme) : Prop where
  klt : FixedKlt hX d ω K hQ
  form : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY
  cartier : ((pointIdeal x hx).comap Y.morphism).IsCartier
  point : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧ (0 < M E ↔ Y.morphism E.1 = x)
  snc : Y.variety.structural.SNC T
  ir : ∀ k, IsIrreducible ((T k).support : Set Y.variety.scheme)
  off : ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (T k).support) →
    discrepancy hX K hQ Y KY E = 0 ∧ M E = 0
  ht : 0 < t
  lower : ∀ E, -1 ≤ discrepancy hX K hQ Y KY E - c * (M E : ℚ)
  before : ∀ u : ℚ, u < c → ∀ E, 0 ≤ rounded (discrepancy hX K hQ Y KY) M u E
  critical : let A := discrepancy hX K hQ Y KY
             ∃ E, A E - c * (M E : ℚ) = -1 ∧ rounded A M c E = -1 ∧ rounded A M t E = 0
  step : let A := discrepancy hX K hQ Y KY
         let D := rounded A M t
         let C := rounded A M c
         ∀ E, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)
  rank : let A := discrepancy hX K hQ Y KY
         jumpRank Y.variety (rounded A M t) (rounded A M c) = 1
  pair : let A := discrepancy hX K hQ Y KY
         Both Y.variety KY M (rounded A M t) (rounded A M c)
           (pullbackQCartier hX Y.morphism (rationalize X.scheme K + 0) hQ)
           t c (common hQ t c) Bt Lt Bc Lc

variable {hX : X.IsNormal} {Y : BirationalModel X} {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    {KY M Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c : ℚ}
    {n : ℕ} {T : Fin n → Y.variety.scheme.IdealSheafData}

/-- Consume already unpacked first-wall data without selecting a new wall. -/
theorem on_fixed (hk : FixedKlt hX d ω K hQ) (log : LogPoint Y x hx)
    (hY : IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY)
    (hm : ∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧ (0 < M E ↔ Y.morphism E.1 = x))
    (ht : 0 < t) (htc : t < c) (snc : Y.variety.structural.SNC T)
    (ir : ∀ k, IsIrreducible ((T k).support : Set Y.variety.scheme))
    (off : ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (T k).support) →
      discrepancy hX K hQ Y KY E = 0 ∧ M E = 0) :
    let A := discrepancy hX K hQ Y KY
    let D := rounded A M t
    let C := rounded A M c
    (∀ E, -1 ≤ A E - c * (M E : ℚ)) → (∀ u : ℚ, u < c → ∀ E, 0 ≤ rounded A M u E) →
    (∃ E, A E - c * (M E : ℚ) = -1 ∧ C E = -1 ∧ D E = 0) →
    (∀ E, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)) → jumpRank Y.variety D C = 1 →
    ∃ Bt Lt Bc Lc, First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc := by
  intro A D C lower before crit step rank
  have hf := free_point Y x hx log.1 (M := M) (fun E ↦ (hm E).1)
  obtain ⟨Bt,Lt,Bc,Lc,h⟩ := clear_both hX Y.morphism hQ Y.normal KY hf ht htc
  exact ⟨Bt,Lt,Bc,Lc,hk,hY,log.1,hm,snc,ir,off,ht,lower,before,crit,step,rank,h⟩

/-- The pair is chosen *before* the cover and its actual jump rank is retained. -/
theorem uniform (hk : FixedKlt hX d ω K hQ) (log : LogPoint Y x hx)
    (w : UniformWall hX Y x d ω K hQ) :
    ∃ (KY M : WeilDivisor Y.variety.scheme) (t c : ℚ) (n : ℕ)
      (T : Fin n → Y.variety.scheme.IdealSheafData) (Bt Lt Bc Lc : WeilDivisor Y.variety.scheme),
      First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc ∧
      ∀ {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z] (p : Z ⟶ Y.variety.scheme)
        [IsFinite p] [Etale p],
        letI := Y.proper
        let A := discrepancy hX K hQ Y KY
        jumpRank (overBase (p ≫ Y.morphism)) (lift p (rounded A M t)) (lift p (rounded A M c)) =
          Nat.card (branches (p ≫ Y.morphism) x) := by
  obtain ⟨KY,M,c,t,hY,hm,ht,htc,⟨n,T,snc,ir,off⟩,lo,bef,crit,step,rk,cov⟩ := w
  obtain ⟨Bt,Lt,Bc,Lc,h⟩ := on_fixed hk log hY hm ht htc snc ir off lo bef crit step rk
  exact ⟨KY,M,t,c,n,T,Bt,Lt,Bc,Lc,h,cov⟩

namespace First
variable (h : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
include h

/-- It is the *same* point ideal, schematically, with the original labels. -/
theorem point_product :
    ∃ e : Fin n → PrimeDivisor Y.variety.scheme, Function.Injective e ∧
      (∀ i, IsGenericPoint (e i).1 ((T i).support : Set Y.variety.scheme)) ∧
      ((pointIdeal x hx).comap Y.morphism) = ∏ i, T i ^ (M (e i)).toNat := by
  obtain ⟨e,inj,gen,eq,_⟩ := boundary_product Y x hx h.cartier (M := M)
    (fun E ↦ (h.point E).1) h.snc h.ir (fun E ho ↦ (h.off E ho).2)
  exact ⟨e,inj,gen,eq⟩

/-- Scheme-theoretic point multiplicities, the original SNC supports and
both actual lifted wall divisors, over the composite map and the same hQ. -/
theorem upstairs {Z : Scheme.{0}} [IsIntegral Z] [IsNoetherian Z]
    (p : Z ⟶ Y.variety.scheme) [IsFinite p] [Etale p] :
    letI := Y.proper
    letI := dominant p
    let W := overBase (p ≫ Y.morphism)
    let P := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme K + 0) hQ
    let A := discrepancy hX K hQ Y KY
    W.IsNormal ∧ W.structural.SNC (fun k ↦ (T k).comap p) ∧
    (∀ F : PrimeDivisor Z, (∀ k, F.1 ∉ ((T k).comap p).support) →
      (rationalize Z (lift p KY) - P) F = 0 ∧ lift p M F = 0) ∧
    (∀ F : PrimeDivisor Z, 0 ≤ lift p M F ∧ ((lift p M F).toNat : ℕ∞) =
      ((pointIdeal x hx).comap (p ≫ Y.morphism)).colength F.1 ∧
      (0 < lift p M F ↔ (p ≫ Y.morphism) F.1 = x)) ∧
    Both W (lift p KY) (lift p M) (lift p (rounded A M t)) (lift p (rounded A M c)) P
      t c (common hQ t c) (lift p Bt) (lift p Lt) (lift p Bc) (lift p Lc) := by
  have := Y.proper
  have := dominant p
  have := h.snc.smooth
  let W := overBase (p ≫ Y.morphism)
  have hw : W.IsNormal := normal_of_smooth (p ≫ Y.variety.structural)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  obtain ⟨snc,off⟩ := cover_support hX Y.morphism hQ (K := KY) (M := M) h.snc h.off Y.normal hw p hs
  exact ⟨hw,snc,off,lift_multiplicity Y x hx p h.cartier (M := M) (fun E ↦ (h.point E).1),
    h.pair.cover hX Y.morphism hQ Y.normal hw p⟩

end First
#print axioms on_fixed
#print axioms uniform
#print axioms First.point_product
#print axioms First.upstairs
end Q478.Fraction60
