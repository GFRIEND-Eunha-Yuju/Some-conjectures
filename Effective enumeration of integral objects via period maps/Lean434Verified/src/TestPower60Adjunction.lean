import TestPower60Packet

/-! # The adjoint line at the terminal divisor of a wall

`B` is the integral numerator of the round-up defect. Thus the moving
system is `m • (R - K - C) - B`, not `m • (R - K - C) + B`. Restriction
uses base change of invertible modules, not pullback of rational functions
along a closed immersion. No vanishing or duality hypothesis is used. -/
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
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 750000

variable {W : ComplexVariety} {hw : W.IsNormal} {P : RationalWeilDivisor W.scheme}
    {K Q M J B L R C : WeilDivisor W.scheme} {v : ℚ} {m : ℕ} {j : ℤ}
    {b : (divMod W hw Q).H j} {Z : Scheme.{0}} {i : Z ⟶ W.scheme}
    {H D T U A I : W.scheme.Line} {h d f g k : Frames W}

/-- The actual terminal divisor with its selected components removed has
exactly the old clearing data, including its denominator and moving system. -/
theorem Separate.terminal (s : Separate W K M Q P v m J B L) (hr : R = Q - J + C) :
    Cleared W K M (R - C) P v m B L ∧ m • (R - K - C) - B = L := by
  rw [hr,add_sub_cancel_right,show Q - J + C - K - C = Q - J - K by abel]
  exact ⟨s.clear,by rw [s.clear.integral,add_sub_cancel_left]⟩

/-- A line model of an ambient divisor restricts to the pullback of its
order sheaf. In particular this applies even when `i` factors through the
support of the divisor. -/
theorem restrict_model (hw : W.IsNormal) (i : Z ⟶ W.scheme) (ht : Models W R f T) :
    Nonempty ((i.lineMap T).toMod.Equiv (i.map𝒪.pullMod (divMod W hw R))) := by
  obtain ⟨e⟩ := ht.equiv hw
  let u := i.map𝒪.mapLine T
  let c := u.precomp e.symm.toHom
  have hc : c.IsBC := (u.precomp_isBC_iff e.symm.toHom
    (fun x ↦ (e.symm _).bijective)).mpr (i.map𝒪.isBC_mapLine T)
  exact ⟨(ModSh.Equiv.ofBijective c.fromPull (c.isBC_iff_bijective_fromPull.mp hc)).symm⟩

/-- The six lines on the same ambient model. `T` represents the terminal
order sheaf, `H` the specified canonical divisor and `D` the selected sum.
`U`, `A`, `I` are the residual root, moving part and boundary of one Root. -/
structure WallAdjunction (W : ComplexVariety) (R K C B L : WeilDivisor W.scheme)
    (m : ℕ) (T H D U A I : W.scheme.Line) : Prop where
  terminal : ∃ t, Models W R t T
  canonical : ∃ h, Models W K h H
  selected : ∃ d, Models W C d D
  root : ∃ f g k, Root W (R-C) K B L m f g k U A I
  strip : T / D / H = U

/-- Keep the supplied root and the supplied models, rather than choosing
independent lines for a numerical relation. -/
theorem adjunction_of_root (hw : W.IsNormal) (hr : R = Q - J + C)
    (r : Root W (Q-J) K B L m f g k U A I) (hk : Models W K h H) (hd : Models W C d D) :
    WallAdjunction W R K C B L m (H * U * D) H D U A I := by
  subst R
  have he := hk.mul r.root hw
  rw [add_sub_cancel] at he
  refine ⟨⟨_,he.mul hd hw⟩,⟨_,hk⟩,⟨_,hd⟩,⟨f,g,k,?_⟩,?_⟩
  · rwa [add_sub_cancel_right]
  · rw [mul_div_cancel_right,mul_div_cancel_left]

/-- A positive multiple after subtraction of the boundary is generated. -/
theorem WallAdjunction.power (a : WallAdjunction W R K C B L m T H D U A I) :
    (T / D / H)^m = I * A ∧ (T / D / H)^m / I = A ∧ A.GloballyGenerated := by
  obtain ⟨_,_,_,r⟩ := a.root
  rw [a.strip,r.power,mul_div_cancel_left]
  exact ⟨rfl,rfl,r.gg⟩

/-- The sheaf identifications and the *same* power relation on the target
of restriction. No normality, flatness or irreducibility is required of `Z`. -/
structure RestrictedAdjunction (W : ComplexVariety) (hw : W.IsNormal)
    (R K C B L : WeilDivisor W.scheme) (m : ℕ) {Z : Scheme.{0}} (i : Z ⟶ W.scheme)
    (T H D U A I : Z.Line) : Prop where
  terminal : Nonempty (T.toMod.Equiv (i.map𝒪.pullMod (divMod W hw R)))
  canonical : Nonempty (H.toMod.Equiv (i.map𝒪.pullMod (divMod W hw K)))
  selected : Nonempty (D.toMod.Equiv (i.map𝒪.pullMod (divMod W hw C)))
  residual : Nonempty (U.toMod.Equiv (i.map𝒪.pullMod (divMod W hw (R-K-C))))
  moving : Nonempty (A.toMod.Equiv (i.map𝒪.pullMod (divMod W hw L)))
  boundary : Nonempty (I.toMod.Equiv (i.map𝒪.pullMod (divMod W hw B)))
  strip : T / D / H = U
  power : U^m = I * A
  cleared : (T / D / H)^m / I = A
  gg : A.GloballyGenerated

theorem WallAdjunction.restrict (a : WallAdjunction W R K C B L m T H D U A I)
    (hw : W.IsNormal) (i : Z ⟶ W.scheme) :
    RestrictedAdjunction W hw R K C B L m i (i.lineMap T) (i.lineMap H) (i.lineMap D)
      (i.lineMap U) (i.lineMap A) (i.lineMap I) := by
  obtain ⟨_,ht⟩ := a.terminal
  obtain ⟨_,hk⟩ := a.canonical
  obtain ⟨_,hd⟩ := a.selected
  obtain ⟨_,_,_,r⟩ := a.root
  refine ⟨restrict_model hw i ht,restrict_model hw i hk,restrict_model hw i hd,?_,
    restrict_model hw i r.moving,restrict_model hw i r.fixed,?_,?_,?_,r.gg.pull i⟩
  · rw [show R - K - C = R - C - K by abel]
    exact restrict_model hw i r.root
  · rw [← map_div,← map_div,a.strip]
  · rw [← map_pow,r.power,map_mul]
  · rw [← map_div,← map_div,← map_pow,← map_div,a.power.2.1]

/-- The *given* nonzero class, not just an abstract nonvanishing statement,
can be read in the line model in its original degree. -/
theorem RestrictedAdjunction.transport {T H D U A I : Z.Line}
    (a : RestrictedAdjunction W hw R K C B L m i T H D U A I) (q : ℤ)
    (z : (i.map𝒪.pullMod (divMod W hw R)).H q) (hz : z ≠ 0) :
    ∃ (e : T.toMod.Equiv (i.map𝒪.pullMod (divMod W hw R))) (y : T.toMod.H q),
      y ≠ 0 ∧ e.toHom.H q y = z := by
  obtain ⟨e⟩ := a.terminal
  obtain ⟨y,hy⟩ := (e.toHom.bijective_H (fun x ↦ (e x).bijective) q).2 z
  exact ⟨e,y,fun h0 ↦ hz (hy.symm.trans (by rw [h0,map_zero])),hy⟩

/-- The packet supplies the root and smoothness needed to realize every
terminal sum, without a new choice of the canonical model. -/
theorem Packet.adjunction (p : Packet W hw K M Q P v m J B L j b)
    (hr : R = Q - J + C) (hk : Models W K h H) :
    ∃ D U A I, WallAdjunction W R K C B L m (H * U * D) H D U A I := by
  obtain ⟨_,_,_,snc,_,⟨_,_,_,_,_,_,r⟩,_⟩ := p
  have := snc.smooth
  obtain ⟨_,c⟩ := charts_of_equations (smooth_equation W C)
  obtain ⟨_,hd⟩ := c.model hw
  exact ⟨_,_,_,_,adjunction_of_root hw hr r hk hd⟩

#print axioms Separate.terminal
#print axioms restrict_model
#print axioms adjunction_of_root
#print axioms WallAdjunction.power
#print axioms WallAdjunction.restrict
#print axioms RestrictedAdjunction.transport
#print axioms Packet.adjunction
end Q478.Power60
