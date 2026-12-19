import TestWall58Cover

/-! For the SAME log model, form, threshold, closed point and cover an actual
failure of higher cohomology is forced.  No cohomological hypothesis is
part of the input. -/
noncomputable section
namespace Q478.Wall58
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.ModSh OAI.RelativeDenominators
open OAI.RelativeDenominators.EffectiveBase Q478.Vanish57 Q478.Discrepancy56
open OAI.NumberTheory.Vojta.Geometry Positive.TheoremSix.Descent56
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000
variable {X : ComplexVariety} (hX : X.IsNormal)
    (Y : BirationalModel X) (x : X.scheme)

/-- A nonzero class for one of the actual rounded divisors upstairs. -/
def PositiveClass {V : ComplexVariety} (hn : V.IsNormal) (D : WeilDivisor V.scheme) : Prop :=
  ∃ (j : ℕ), 0 < j ∧ ∃ a : (divMod V hn D).H j, a ≠ 0

lemma class_of_bad_map (V : ComplexVariety) (hn : V.IsNormal) (D C : WeilDivisor V.scheme)
    (h : ∀ E, C E ≤ D E) (j : ℕ) (hj : 0 < j)
    (bad : ¬ Function.Bijective ((inc V hn D C h).H j)) :
    PositiveClass hn D ∨ PositiveClass hn C := by
  by_contra! no
  have zd (a : (divMod V hn D).H j) : a = 0 := by_contra fun he ↦ no.1 ⟨j,hj,a,he⟩
  have zc (a : (divMod V hn C).H j) : a = 0 := by_contra fun he ↦ no.2 ⟨j,hj,a,he⟩
  exact bad ⟨fun a b _ ↦ (zc a).trans (zc b).symm, fun a ↦ ⟨0,(zd _).trans (zd a).symm⟩⟩

/-- Local vanishing need only be tested for one of the two nonnegative
rational parameters of this point ideal, on this integral finite étale cover. -/
def LocalCounterexample : Prop :=
  ∃ hx : IsClosed ({x} : Set X.scheme), genericPoint X.scheme ≠ x ∧
    IsProjective Y.morphism ∧ Smooth Y.variety.structural ∧ LogPoint Y x hx ∧
    ∃ (d : ℕ) (_ : topologicalKrullDim X.scheme = d) (ω : RationalTopForms X d)
      (K : WeilDivisor X.scheme) (hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)),
      FixedKlt hX d ω K hQ ∧
      ∃ (KY M : WeilDivisor Y.variety.scheme) (u : ℚ), 0 < u ∧
        IsDivisorOfForm Y.variety d (fieldPullback Y.fieldEquiv d ω) KY ∧
        (∀ E, IsLeast (ordersAt Y.morphism x E) (M E) ∧ 0 ≤ M E ∧
          (0 < M E ↔ Y.morphism E.1 = x)) ∧
        let A := discrepancy hX K hQ Y KY
        (∃ (n : ℕ) (B : Fin n → Y.variety.scheme.IdealSheafData), Y.variety.structural.SNC B ∧
          (∀ k, IsIrreducible ((B k).support : Set Y.variety.scheme)) ∧
          ∀ E : PrimeDivisor Y.variety.scheme, (∀ k, E.1 ∉ (B k).support) → A E = 0 ∧ M E = 0) ∧
        (∀ E, -1 ≤ A E - u * (M E : ℚ)) ∧
        ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (_ : IsNoetherian Z)
          (p : Z ⟶ Y.variety.scheme) (_ : IsFinite p) (_ : Etale p),
          letI := Y.proper
          let r := Nat.card (branches (p ≫ Y.morphism) x)
          0 < r ∧ r ∣ sheetDegree p ∧ 2 * r ≤ sheetDegree p ∧ r < sheetDegree p ∧
          ∃ hw : (overBase (p ≫ Y.morphism)).IsNormal, PositiveClass hw (lift p (rounded A M u))

theorem local_counterexample (bad : LogLossAt hX Y x) : LocalCounterexample hX Y x := by
  obtain ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,unif,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt⟩ := bad
  obtain ⟨KY,M,c,t,hKY,hM,ht,htc,snc,hl,_,_,step,_,rank⟩ := unif
  have := Y.proper
  let W := overBase (p ≫ Y.morphism)
  let A := discrepancy hX K hQ Y KY
  let D := rounded A M t
  let C := rounded A M c
  have hw : W.IsNormal := normal_of_smooth (p ≫ Y.variety.structural)
  have struct : W.structural = p ≫ Y.variety.structural := by
    change (p ≫ Y.morphism) ≫ X.structural = _
    rw [Category.assoc,Y.over_base]
  have h (E) : C E ≤ D E := by
    have e : D E = C E ∨ (D E = C E + 1 ∧ Y.morphism E.1 = x) := step E
    omega
  have he : jumpRank W (lift p D) (lift p C) = Nat.card (branches (p ≫ Y.morphism) x) := rank p
  obtain ⟨j,hj,b⟩ := cover_defect Y x hx D C h step W hw p struct (he.symm ▸ hr) (he.symm ▸ hlt)
  refine ⟨hx,hxg,proj,sm,log,d,dim,ω,K,hQ,hk,KY,M,?_⟩
  rcases class_of_bad_map W hw (lift p D) (lift p C) (fun F ↦ h (down p F)) j hj b with hD|hC
  · refine ⟨t,ht,hKY,hM,snc,?_,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,hw,hD⟩
    intro E
    exact (hl E).trans (sub_le_sub_left (mul_le_mul_of_nonneg_right htc.le
      (by exact_mod_cast (hM E).2.1 : (0 : ℚ) ≤ (M E : ℚ))) _)
  · exact ⟨c,ht.trans htc,hKY,hM,snc,hl,Z,iz,nz,p,fp,ep,hr,hdiv,htwo,hlt,hw,hC⟩

#print axioms class_of_bad_map
#print axioms local_counterexample
end Q478.Wall58
