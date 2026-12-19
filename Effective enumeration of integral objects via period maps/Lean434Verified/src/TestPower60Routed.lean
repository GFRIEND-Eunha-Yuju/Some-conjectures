import TestPower60Endpoint

/-! Every active component yields a path from the *same* tight lift of
one connecting class. The dimension bound is on the original chart. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.ModSh
open OAI.RelativeDenominators OAI.RelativeDenominators.EffectiveBase
open Q478.Vanish57 Q478.Discrepancy56 Q478.Twist58 Q478.Wall58 Q478.Principal58 Q478.Torsion59
open OAI.NumberTheory.Vojta.Geometry Q478.Fraction60
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {X : ComplexVariety} [IsAffine X.scheme] {hX : X.IsNormal}
    {Y : BirationalModel X} [IsProjective Y.morphism] {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)}
    {d : ℕ} {ω : RationalTopForms X d} {K : WeilDivisor X.scheme}
    {hQ : IsQCartier X.scheme (rationalize X.scheme K + 0)}
    {KY M Bt Lt Bc Lc : WeilDivisor Y.variety.scheme} {t c u : ℚ} {n : ℕ}
    {T : Fin n → Y.variety.scheme.IdealSheafData} {W : ComplexVariety} {hw : W.IsNormal}
    {p : W.scheme ⟶ Y.variety.scheme} [IsFinite p] [Etale p] {i : ℕ}

open scoped Classical

def RoutedTrace (Y : BirationalModel X) (x : X.scheme) (W : ComplexVariety) (hw : W.IsNormal)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (P : RationalWeilDivisor W.scheme) (KY M : WeilDivisor Y.variety.scheme)
    (u : ℚ) (i d index : ℕ) : Prop :=
  let A := rationalize W.scheme (lift p KY) - P
  let f := (p ≫ Y.morphism) ≫ X.scheme.toSpecΓ
  let I := (X.scheme.toSpecΓ x).asIdeal
  let N := divMod W hw (rounded A (lift p M) u)
  letI := N.scalar f.spSections
  i + 1 < d ∧ ∃ r : Γ(X.scheme, ⊤), r ≠ 0 ∧ r ∈ I ∧
    let z := N.smulEnd (f.spSections r)
    ∃ (reg : ∀ y, Function.Injective (z y)) (b : z.range.quotient.H i),
      let j := (i : ℤ)+1
      let a := (exact_quotient z reg).conn (i := (i : ℤ)) rfl b
      a ≠ 0 ∧ (∀ s : Γ(X.scheme, ⊤), s • a = 0 → s ∈ I) ∧
      (∀ c, (reduce z).H i c ≠ b) ∧
      (∀ (B : Type) [CommRing B] (σ : Γ(X.scheme, ⊤) →+* B), σ.Flat → I.map σ ≠ ⊤ →
        ((pullback.fst f (Sp.map σ)).map𝒪.unitMod N).H j a ≠ 0) ∧
      (∃ k : ℕ, 0 < k ∧ ∀ m ≥ k, ∀ {Z : Scheme.{0}} {l : Z ⟶ W.scheme}
        {g : Z ⟶ Sp (Γ(X.scheme, ⊤) ⧸ (I ^ m))},
        IsPullback l g f (Sp.map (Ideal.Quotient.mk (I ^ m))) → (l.map𝒪.unitMod N).H j a ≠ 0) ∧
      ∃ (v : ℚ) (Q : WeilDivisor W.scheme) (z' : (divMod W hw Q).H j),
        0 < u ∧ u < v ∧ Tight W hw A (lift p M) u v j a Q z' ∧
        ∃ B L, Packet W hw (lift p KY) (lift p M) Q P v (index * v.den)
          (ties A (lift p M) Q v) (lift p B) (lift p L) j z' ∧
          ∀ F : ↥(ties A (lift p M) Q v).support,
            Endpoint W hw Q (ties A (lift p M) Q v) (lift p B) j z' (i+1) d F

theorem route_trace (first : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    (dim : topologicalKrullDim X.scheme = d) (hs : W.structural = p ≫ Y.variety.structural)
    {P : RationalWeilDivisor W.scheme} (trace : FullTrace Y x W hw p P KY M u i d hQ.data.index) :
    RoutedTrace Y x W hw p P KY M u i d hQ.data.index := by
  have := first.snc.smooth
  have bd : topologicalKrullDim W.scheme ≤ d := by
    rw [etale_dim Y W p hs,← dim]
    exact model_dim_le Y
  obtain ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,v,Q,z',hu,hv,tight,B,L,pack⟩ := trace
  refine ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,v,Q,z',hu,hv,tight,B,L,pack,?_⟩
  intro F
  have hj : (i : ℤ) + 1 = ((i+1 : ℕ) : ℤ) := by rw [Nat.cast_add,Nat.cast_one]
  have hF := pack.1.vertical F.val (Finsupp.mem_support_iff.mp F.property)
  exact pack.endpoint tight hj bd F (projective_prime Y x hx W p hs Q F.val
    ((first.point (down p F.val)).2.2.mp hF))

#print axioms RoutedTrace
#print axioms route_trace
end Q478.Power60
