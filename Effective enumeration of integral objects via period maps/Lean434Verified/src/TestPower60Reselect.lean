import TestPower60Later

/-! # Reselecting a tight lift after positive perturbation
The initial stable class is taken in the original sheaf.  Neither its later
wall time nor the reduced support is copied from the unperturbed run. -/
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

def AmpleTrace (Y : BirationalModel X) (x : X.scheme) (W : ComplexVariety) (hw : W.IsNormal)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (P : RationalWeilDivisor W.scheme) (KY M : WeilDivisor Y.variety.scheme)
    (u : ℚ) (i d k : ℕ) : Prop :=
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
        ∃ B L, Packet W hw (lift p KY) (lift p M) Q P v ((v-u).den*k)
          (ties A (lift p M) Q v) B L j z' ∧ AmpleMove W L ∧
          ∀ F : ↥(ties A (lift p M) Q v).support,
            Endpoint W hw Q (ties A (lift p M) Q v) B j z' (i+1) d F

variable {P : RationalWeilDivisor W.scheme} {D B L : WeilDivisor W.scheme}
    {k l : ℕ} {U : Fin l → W.scheme.IdealSheafData}

/-- Only the point ideal and the original SNC control are used from `first`.
`P` may now differ from the pullback of K, but the initial sheaf is fixed by `clr`. -/
theorem reselect (first : First hX Y x hx d ω K hQ KY M t c T Bt Lt Bc Lc)
    (log : LogPoint Y x hx) (hg : genericPoint X.scheme ≠ x)
    (dim : topologicalKrullDim X.scheme = d) (hs : W.structural = p ≫ Y.variety.structural)
    (hu : 0 < u) (snc : W.structural.SNC U)
    (off : ∀ F : PrimeDivisor W.scheme, (∀ a, F.1 ∉ (U a).support) →
      (rationalize W.scheme (lift p KY) - P) F = 0 ∧ lift p M F = 0)
    (clr : Cleared W (lift p KY) (lift p M) D P u k B L) (amp : AmpleMove W L)
    (stable : Stable ((p ≫ Y.morphism) ≫ X.scheme.toSpecΓ) (X.scheme.toSpecΓ x).asIdeal
      (divMod W hw D) i) : AmpleTrace Y x W hw p P KY M u i d k := by
  have := first.snc.smooth
  have := snc.smooth
  let A := rationalize W.scheme (lift p KY) - P
  have hm := fun E ↦ (first.point E).1
  have pos := fun E ↦ (first.point E).2.1
  have atx := fun E ↦ (first.point E).2.2.mp
  have hf : FreeDiv W (-(lift p M)) := by
    have e : -lift p M = lift p (-M) := by ext F; rfl
    rw [e]
    exact (free_point Y x hx first.cartier (M := M) hm).cover Y.normal W hw p
  rw [← clr.wall] at stable
  have co := common Y x W hw p A M u i hx log hm pos hs stable
  have vis := visible Y x W hw p A M u i d T hx hg dim hs first.snc
    (fun E h ↦ (first.off E h).2) atx co
  obtain ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,R,F,v,hv,_,win,tie,same,_,l,z,lifted,nz⟩ := vis
  obtain ⟨Q,z',_,tight⟩ := tighten_lift win tie same l z lifted nz
  obtain ⟨_,B',L',_,_,next,amp'⟩ := later_ample hw clr amp hf hv.le
  have sep := separate (fun G ↦ pos (down p G)) tight.win tight.same next
  have proj := fun G (hG : 0 < lift p M G) ↦ projective_prime Y x hx W p hs Q G (atx (down p G) hG)
  have pack := sep.packet snc off proj tight
  refine ⟨lt,r,hr,mem,reg,b,ha,ann,fail,flat,thick,v,Q,z',hu,hv,tight,B',L',pack,amp',?_⟩
  intro G
  have bd : topologicalKrullDim W.scheme ≤ d := by
    rw [etale_dim Y W p hs,← dim]
    exact model_dim_le Y
  have hj : (i : ℤ) + 1 = ((i+1 : ℕ) : ℤ) := by rw [Nat.cast_add,Nat.cast_one]
  exact pack.endpoint tight hj bd G (proj G.val (sep.vertical G.val (Finsupp.mem_support_iff.mp G.property)))

#print axioms AmpleTrace
#print axioms reselect
end Q478.Power60
