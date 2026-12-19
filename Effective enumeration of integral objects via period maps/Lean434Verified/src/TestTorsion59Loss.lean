import TestTorsion59Stable

/-! A local test on the fixed klt model. The flat map in `DiesNear` may
be chosen after the class. It need not be faithfully flat away from x. -/
noncomputable section
namespace Q478.Torsion59
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Q478.Wall58 Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 760000

/-- This geometric test requires no global vanishing. -/
def DiesNear {A : Type} [CommRing A] {Z : Scheme.{0}} (f : Z ⟶ Sp A) (I : Ideal A)
    (M : ModSh.{0,0,0} Z.𝒪) (i : ℕ) : Prop :=
  ∀ a : M.H ((i : ℤ)+1), ∃ (B : Type) (_ : CommRing B) (σ : A →+* B),
    σ.Flat ∧ I.map σ ≠ ⊤ ∧ ((pullback.fst f (Sp.map σ)).map𝒪.unitMod M).H ((i : ℤ)+1) a = 0

lemma Stable.not_diesNear {A : Type} [CommRing A] {Z : Scheme.{0}} {f : Z ⟶ Sp A}
    {I : Ideal A} {M : ModSh.{0,0,0} Z.𝒪} {i : ℕ} (bad : Stable f I M i) :
    ¬ DiesNear f I M i := by
  obtain ⟨r,_,_,reg,b,_,_,_,persists⟩ := bad
  intro dies
  obtain ⟨B,cB,σ,flat,hit,h⟩ := dies ((exact_quotient _ reg).conn (i := (i : ℤ)) rfl b)
  exact persists B σ flat hit h

variable {X : ComplexVariety} [IsAffine X.scheme] (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- All geometric data use the original point and one common klt witness.
The flat test is only needed for the two rounded divisors at the first jump. -/
def StableLoss : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      FixedKlt hX d ω K hQ ∧
      ∃ (KY M : WeilDivisor Y.variety.scheme) (c t : ℚ),
        IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
        (∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧
          (0 < M E ↔ Y.morphism E.1 = x)) ∧ 0 < t ∧ t < c ∧
        let A := discrepancy hX K hQ Y KY
        let D := rounded A M t
        let C := rounded A M c
        (∃ (n : ℕ) (B : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC B ∧
          (∀ k, IsIrreducible ((B k).support : Set Y.variety.scheme)) ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (B k).support) → A E = 0 ∧ M E = 0) ∧
        (∀ E, -1 ≤ A E - c * (M E : ℚ)) ∧ (∀ u : ℚ, u < c → ∀ E, 0 ≤ rounded A M u E) ∧
        (∃ E, A E - c * (M E : ℚ) = -1 ∧ C E = -1 ∧ D E = 0) ∧
        (∀ E, D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x)) ∧
        jumpRank Y.variety D C = 1 ∧
        ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
          (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
          letI := Y.proper
          let W := overBase (p ≫ Y.morphism)
          let r := Nat.card (branches (p ≫ Y.morphism) x)
          0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
          jumpRank W (lift p D) (lift p C) = r ∧
          ∃ (hw : W.IsNormal) (i : ℕ) (u : ℚ), (u = t ∨ u = c) ∧
            let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
            let I := (X.scheme.toSpecΓ x).asIdeal
            let N := divMod W hw (lift p (rounded A M u))
            Stable f I N i ∧ ¬ DiesNear f I N i

theorem stable_loss (bad : LogLossAt hX Y x) : StableLoss hX Y x := by
  obtain ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,unif,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt⟩ := bad
  obtain ⟨KY,M,c,t,hKY,hM,ht,htc,snc,hl,hb,hcrit,step,hbase,rank⟩ := unif
  have := Y.proper
  let W := overBase (p ≫ Y.morphism)
  let A := discrepancy hX K hQ Y KY
  let D := rounded A M t
  let C := rounded A M c
  have hw : W.IsNormal := normal_of_smooth (p ≫ Y.variety.structural)
  have hs : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  have h (E) : C E ≤ D E := by
    have e : D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x) := step E
    omega
  have he : jumpRank W (lift p D) (lift p C) = Nat.card (branches (p ≫ Y.morphism) x) := rank p
  obtain ⟨i,fail⟩ := stable_of_gap Y x W hw p hs hx D C h step (he.symm ▸ hr) (he.symm ▸ hlt)
  refine ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,c,t,hKY,hM,ht,htc,snc,hl,hb,hcrit,
    step,hbase,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,he,hw,i,?_⟩
  rcases fail with hD|hC
  · exact ⟨t,Or.inl rfl,hD,hD.not_diesNear⟩
  · exact ⟨c,Or.inr rfl,hC,hC.not_diesNear⟩

#print axioms Stable.not_diesNear
#print axioms stable_loss
end Q478.Torsion59
