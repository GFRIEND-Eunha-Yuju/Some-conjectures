import TestPower60AdjunctionCover

/-! # Restriction at the actual terminal sum

The sum is written out to be definitionally the endpoint's reduced sum,
without importing the sweep or the choice of route. The same base system
works for every selected set and every model of its closed intersection. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {Q J B L : WeilDivisor W.scheme}
    {v : ℚ} {j : ℤ} {b : (divMod W hw Q).H j} {Z : Scheme.{0}}
    {X : ComplexVariety} {hX : X.IsNormal} {Y : BirationalModel X}
    {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)} {d : ℕ} {ω : RationalTopForms X d}
    {KX : WeilDivisor X.scheme} {hQ : IsQCartier X.scheme (rationalize X.scheme KX + 0)}
    {KY N Bt Lt Bc Lc BY LY : WeilDivisor Y.variety.scheme} {t c : ℚ} {n : ℕ}
    {S : Fin n → Y.variety.scheme.IdealSheafData} {H U A I : Y.variety.scheme.Line}

/-- Pull the explicit factors to `Z`, with their order sheaves identified
on `Y`. The point line has exponent `q = m*v > 0`, not a rounded exponent. -/
theorem BaseSystem.factors (base : BaseSystem hX Y hQ KY N v BY LY H U A I)
    (a : Z ⟶ Y.variety.scheme) :
    ∃ (q : ℕ) (E F : Z.Line), 0 < q ∧ (q : ℚ) = ((hQ.data.index * v.den : ℕ) : ℚ) * v ∧
      Nonempty (E.toMod.Equiv (a.map𝒪.pullMod
        (divMod Y.variety Y.normal (-indexedPull hX Y.morphism hQ)))) ∧
      Nonempty (F.toMod.Equiv (a.map𝒪.pullMod (divMod Y.variety Y.normal (-N)))) ∧
      E.GloballyGenerated ∧ F.GloballyGenerated ∧ a.lineMap A = E^v.den * F^q := by
  obtain ⟨q,E,F,hq,eq,⟨_,he⟩,⟨_,hf⟩,ge,gf,_,ha⟩ := base.positive
  refine ⟨q,a.lineMap E,a.lineMap F,hq,eq,restrict_model Y.normal a he,
    restrict_model Y.normal a hf,ge.pull a,gf.pull a,?_⟩
  rw [ha,map_mul,map_pow,map_pow]

/-- Apply to the `Packet` in the trace. No nonzero class or cohomological
vanishing is needed for the identities. The final implication transports
any given endpoint class by the actual terminal module isomorphism. -/
theorem terminal_on_stratum [IsAffine X.scheme]
    (first : First hX Y x hx d ω KX hQ KY N t c S Bt Lt Bc Lc) (hv : 0 < v)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p] :
    letI := dominant p
    let P := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme KX + 0) hQ
    let m := hQ.data.index * v.den
    Packet W hw (lift p KY) (lift p N) Q P v m J B L j b →
    0 < m ∧ (∀ G, 0 ≤ B G ∧ B G < (m : ℤ)) ∧
    ∃ BY LY H U A I, BaseSystem hX Y hQ KY N v BY LY H U A I ∧ B = lift p BY ∧ L = lift p LY ∧
      ∀ w : Finset ↥J.support,
        let C : WeilDivisor W.scheme := ∑ G ∈ w, Finsupp.single G.val 1
        let R := Q - J + C
        m • (R - lift p KY - C) - B = L ∧
        ∃ D : W.scheme.Line,
          let T := p.lineMap H * p.lineMap U * D
          WallAdjunction W R (lift p KY) C B L m T (p.lineMap H) D (p.lineMap U)
            (p.lineMap A) (p.lineMap I) ∧
          ∀ {Z : Scheme.{0}} (i : Z ⟶ W.scheme) [IsClosedImmersion i],
            i.ker = multiIdeal (centres J.support) (w : Set ↥J.support) →
            Smooth (i ≫ W.structural) ∧
            RestrictedAdjunction W hw R (lift p KY) C B L m i (i.lineMap T)
              ((i ≫ p).lineMap H) (i.lineMap D) ((i ≫ p).lineMap U) ((i ≫ p).lineMap A)
              ((i ≫ p).lineMap I) ∧
            ∀ z : (i.map𝒪.pullMod (divMod W hw R)).H j, z ≠ 0 →
              ∃ (e : (i.lineMap T).toMod.Equiv (i.map𝒪.pullMod (divMod W hw R)))
                (y : (i.lineMap T).toMod.H j), y ≠ 0 ∧ e.toHom.H j y = z := by
  have := dominant p
  intro P m pack
  have sep := pack.1
  have snc := pack.2.2.2.2.1
  obtain ⟨BY,LY,H,U,A,I,base⟩ := base_system first hv
  obtain ⟨_,eb,el⟩ := sep.identify (base.clear.cover hX Y.morphism hQ Y.normal hw p)
  refine ⟨sep.clear.pos,sep.frac,BY,LY,H,U,A,I,base,eb,el,?_⟩
  intro w C R
  have hr : R = Q - J + C := rfl
  obtain ⟨_,_,_,D,adj⟩ := base.terminal p hr pack
  refine ⟨(sep.terminal hr).2,D,adj,?_⟩
  intro Z i _ hi
  have re := adj.restrict hw i
  refine ⟨(snc.stratum (w : Set ↥J.support) hi).smooth,?_,re.transport j⟩
  simpa only [Scheme.Hom.comp_lineMap,MonoidHom.comp_apply] using re

#check terminal_on_stratum
#check RestrictedAdjunction.cleared
#check RestrictedAdjunction.transport
#print axioms WallAdjunction
#print axioms RestrictedAdjunction
#print axioms BaseSystem.factors
#print axioms terminal_on_stratum
end Q478.Power60
