import TestPower60Adjunction

/-! # A single base system for all terminal closed intersections on a cover

At positive time `v` the base moving line is a product of two generated
lines with strictly positive exponents. We exhibit the two factors rather
than infer ampleness from generation. Only the selected labels need be
chosen upstairs. -/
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

variable {W : ComplexVariety} {hw : W.IsNormal} {Q J B L C R : WeilDivisor W.scheme}
    {v : ℚ} {j : ℤ} {b : (divMod W hw Q).H j}

/-- Identify all three divisors, not just their numerical or rational classes. -/
lemma Separate.identify {K M D B' L' : WeilDivisor W.scheme} {P : RationalWeilDivisor W.scheme}
    {m : ℕ} (s : Separate W K M Q P v m J B L) (c : Cleared W K M D P v m B' L') :
    Q - J = D ∧ B = B' ∧ L = L' := by
  refine ⟨s.clear.wall.symm.trans c.wall,?_,?_⟩
  · ext F
    apply Int.cast_injective (α := ℚ)
    exact DFunLike.congr_fun (s.clear.boundary.trans c.boundary.symm) F
  · ext F
    apply Int.cast_injective (α := ℚ)
    exact DFunLike.congr_fun (s.clear.mult.trans c.mult.symm) F

variable {X : ComplexVariety} {hX : X.IsNormal} {Y : BirationalModel X}
    {x : X.scheme} {hx : IsClosed ({x} : Set X.scheme)} {d : ℕ} {ω : RationalTopForms X d}
    {KX : WeilDivisor X.scheme} {hQ : IsQCartier X.scheme (rationalize X.scheme KX + 0)}
    {KY N Bt Lt Bc Lc BY LY : WeilDivisor Y.variety.scheme} {t c : ℚ} {n : ℕ}
    {S : Fin n → Y.variety.scheme.IdealSheafData} {H U A I : Y.variety.scheme.Line}

/-- `E` models the negative indexed pullback and `F` the negative point
divisor. The powers in the displayed product use the actual index and time. -/
structure BaseSystem (hX : X.IsNormal) (Y : BirationalModel X) {KX : WeilDivisor X.scheme}
    (hQ : IsQCartier X.scheme (rationalize X.scheme KX + 0)) (KY N : WeilDivisor Y.variety.scheme)
    (v : ℚ) (BY LY : WeilDivisor Y.variety.scheme) (H U A I : Y.variety.scheme.Line) : Prop where
  canonical : ∃ h, Models Y.variety KY h H
  clear : Cleared Y.variety KY N (rounded (discrepancy hX KX hQ Y KY) N v)
    (pullbackQCartier hX Y.morphism (rationalize X.scheme KX + 0) hQ) v
    (hQ.data.index * v.den) BY LY
  root : ∃ f g k, Root Y.variety (rounded (discrepancy hX KX hQ Y KY) N v) KY BY LY
    (hQ.data.index * v.den) f g k U A I
  positive : ∃ (q : ℕ) (E F : Y.variety.scheme.Line),
    0 < q ∧ (q : ℚ) = ((hQ.data.index * v.den : ℕ) : ℚ) * v ∧
    (∃ e, Models Y.variety (-indexedPull hX Y.morphism hQ) e E) ∧
    (∃ a, Models Y.variety (-N) a F) ∧ E.GloballyGenerated ∧ F.GloballyGenerated ∧
    LY = v.den • (-indexedPull hX Y.morphism hQ) + q • (-N) ∧ A = E^v.den * F^q

/-- Choose the models once on `Y` before making any étale cover or any
choice of terminal stratum. The point Cartier datum comes from `first`. -/
theorem base_system [IsAffine X.scheme]
    (first : First hX Y x hx d ω KX hQ KY N t c S Bt Lt Bc Lc) (hv : 0 < v) :
    ∃ BY LY H U A I, BaseSystem hX Y hQ KY N v BY LY H U A I := by
  have := first.snc.smooth
  have hf := free_point Y x hx first.cartier (M := N) (fun E ↦ (first.point E).1)
  have he := free_index hX Y.morphism hQ Y.normal
  let m := hQ.data.index * v.den
  have hm : 0 < m := Nat.mul_pos hQ.data.index_pos v.den_pos
  obtain ⟨q,hq⟩ := nat_coeff hv.le (show v.den ∣ m from dvd_mul_left _ _)
  have hqpos : 0 < q := by
    have h : (0 : ℚ) < q := hq.symm ▸ mul_pos (Nat.cast_pos.mpr hm) hv
    exact_mod_cast h
  obtain ⟨BY,LY,clr⟩ := clear_at hX Y.morphism hQ Y.normal KY hf hv.le hm
    (dvd_mul_right _ _) (dvd_mul_left _ _)
  have eq : LY = v.den • (-indexedPull hX Y.morphism hQ) + q • (-N) := by
    ext G
    apply Int.cast_injective (α := ℚ)
    have ev : (LY G : ℚ) = (m : ℚ) *
        (-pullbackQCartier hX Y.morphism (rationalize X.scheme KX + 0) hQ G - v * (N G : ℚ)) :=
      DFunLike.congr_fun clr.mult G
    rw [ev]
    simp only [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,Finsupp.neg_apply]
    push_cast
    rw [indexedPull_apply,hq]
    dsimp only [m]
    push_cast
    ring
  obtain ⟨_,ch⟩ := charts_of_equations (smooth_equation Y.variety KY)
  obtain ⟨H,hh⟩ := ch.model Y.normal
  obtain ⟨_,ce⟩ := charts_of_equations he.equations
  obtain ⟨E,e⟩ := ce.model Y.normal
  obtain ⟨_,cf⟩ := charts_of_equations hf.equations
  obtain ⟨F,a⟩ := cf.model Y.normal
  have moving := (e.pow Y.normal v.den).mul (a.pow Y.normal q) Y.normal
  rw [← eq] at moving
  obtain ⟨_,_,_,U,_,_,r⟩ := clr.root Y.normal
  have fixed := (r.root.pow Y.normal m).mul (moving.inv Y.normal) Y.normal
  rw [clr.integral,add_assoc,add_neg_cancel,add_zero] at fixed
  refine ⟨BY,LY,H,U,E^v.den * F^q,U^m * (E^v.den * F^q)⁻¹,⟨_,hh⟩,clr,
    ⟨_,_,_,r.root,moving,fixed,moving.generated Y.normal clr.free,?_,?_⟩,
    q,E,F,hqpos,hq,⟨_,e⟩,⟨_,a⟩,e.generated Y.normal he,a.generated Y.normal hf,eq,rfl⟩
  all_goals rw [mul_assoc,inv_mul_cancel,mul_one]

/-- The packet fixes the integral data uniquely. So the chosen system on
`Y` works verbatim for the given `Q`, `J`, `B`, `L` upstairs, whether or
not the packet's existential witness used the same frames. -/
theorem BaseSystem.terminal (base : BaseSystem hX Y hQ KY N v BY LY H U A I)
    (p : W.scheme ⟶ Y.variety.scheme) [IsFinite p] [Etale p]
    (hr : R = Q - J + C) :
    letI := dominant p
    let P := pullbackQCartier hX (p ≫ Y.morphism) (rationalize X.scheme KX + 0) hQ
    Packet W hw (lift p KY) (lift p N) Q P v (hQ.data.index * v.den) J B L j b →
    Q - J = lift p (rounded (discrepancy hX KX hQ Y KY) N v) ∧ B = lift p BY ∧ L = lift p LY ∧
      ∃ D, WallAdjunction W R (lift p KY) C B L (hQ.data.index * v.den)
        (p.lineMap H * p.lineMap U * D) (p.lineMap H) D (p.lineMap U) (p.lineMap A) (p.lineMap I) := by
  have := dominant p
  intro P pack
  obtain ⟨sep,_,_,snc,_⟩ := pack
  have := snc.smooth
  have clr := base.clear.cover hX Y.morphism hQ Y.normal hw p
  obtain ⟨eq,eb,el⟩ := sep.identify clr
  obtain ⟨_,hk⟩ := base.canonical
  obtain ⟨_,_,_,r⟩ := base.root
  have rc := r.cover Y.normal hw p
  rw [← eq,← eb,← el] at rc
  obtain ⟨_,ch⟩ := charts_of_equations (smooth_equation W C)
  obtain ⟨D,hd⟩ := ch.model hw
  exact ⟨eq,eb,el,D,adjunction_of_root hw hr rc (hk.cover Y.normal hw p) hd⟩

#print axioms Separate.identify
#print axioms BaseSystem
#print axioms base_system
#print axioms BaseSystem.terminal
end Q478.Power60
