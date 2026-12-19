import TestPower60GeneralFinite

/-! A sufficiently large block of SNC cuts has no common zero. The same
argument works simultaneously for multiple prescribed twists. -/
noncomputable section
namespace Q478.Power60
open AlgebraicGeometry CategoryTheory Filter Scheme.IdealSheafData
open OAI.NumberTheory.Transcendence
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {Z : Scheme.{0}} {A : Z.Line}

/-- More SNC labels than local relative coordinates cannot all vanish at a
point. In a common linear system this gives actual global generators. -/
theorem snc_generates {S : Scheme.{0}} {g : Z ⟶ S} {m : ℕ}
    {a : Fin m → Z.Raw} {J : Fin m → Z.IdealSheafData}
    (hJ : g.SNC J) (hm : ∀ x, g.rdim x < m)
    (reg : ∀ i, A.Reg (a i)) (stalk : ∀ i x, (J i).stalk x = Ideal.span {a i x}) :
    A.Generates a := by
  refine ⟨reg, fun x => ?_⟩
  by_contra! hn
  have mem (i : Fin m) : x ∈ (J i).support := by
    rw [mem_support_iff_stalk_ne_top, stalk, Ne, Ideal.span_singleton_eq_top]
    exact hn i
  let e : Fin m → {i // x ∈ (J i).support} := fun i => ⟨i, mem i⟩
  have inj : Function.Injective e := fun _ _ h => congrArg Subtype.val h
  obtain ⟨z, hz, _⟩ := hJ.coord x
  have le := (Nat.card_le_card_of_injective _ inj).trans hz.card_le
  rw [Nat.card_fin] at le
  exact (hm x).not_ge le

variable {f : Z ⟶ Sp ℂ} [IsProjective f] {ι : Type} {D : ι → Z.IdealSheafData}

/-- One fixed number of cuts works for every sufficiently large power. The
sections generate and their affine nonvanishing opens cover the whole scheme. -/
theorem general_cover (hD : f.SNC D) (hA : A.IsAmple) :
    ∃ d : ℕ, (∀ x, f.rdim x ≤ d) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (a : Fin (d + 1) → Z.Raw) (J : Fin (d + 1) → Z.IdealSheafData),
        (A ^ n).Generates a ∧
        (∀ i, (∀ x, (J i).stalk x = Ideal.span {a i x}) ∧ IsAffineOpen (J i).support.compl) ∧
        f.SNC (Sum.elim J D) := by
  have := hD.smooth
  have := hA.compactSpace
  obtain ⟨d, hd⟩ := f.isLocallyConstant_rdim.range_finite.bddAbove
  have hdim (x) : f.rdim x ≤ d := hd (Set.mem_range_self x)
  refine ⟨d, hdim, ?_⟩
  filter_upwards [general_powers hD hA] with n hn
  obtain ⟨a, J, ha, snc⟩ := hn (d + 1)
  refine ⟨a, J, ?_, fun i => (ha i).2, snc⟩
  exact snc_generates (snc.restrict Sum.inl_injective) (fun x => Nat.lt_succ_of_le (hdim x))
    (fun i => (ha i).1) (fun i => (ha i).2.1)

/-- For each twist, pick a generating block. The *combined* family, including
all blocks and the old labels, is SNC, not merely each block separately. -/
theorem general_twisted_covers (hD : f.SNC D) (hA : A.IsAmple)
    {κ : Type} [Finite κ] (B : κ → Z.Line) :
    ∃ d : ℕ, (∀ x, f.rdim x ≤ d) ∧ ∀ᶠ n : ℕ in atTop,
      ∃ (a : κ × Fin (d + 1) → Z.Raw) (J : κ × Fin (d + 1) → Z.IdealSheafData),
        (∀ i, (A ^ n * B i).Generates (fun j => a (i, j))) ∧
        (∀ p, (∀ x, (J p).stalk x = Ideal.span {a p x}) ∧ IsAffineOpen (J p).support.compl) ∧
        f.SNC (Sum.elim J D) := by
  have := hD.smooth
  have := hA.compactSpace
  obtain ⟨d, hd⟩ := f.isLocallyConstant_rdim.range_finite.bddAbove
  have hdim (x) : f.rdim x ≤ d := hd (Set.mem_range_self x)
  refine ⟨d, hdim, ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hA.eventually_isVeryAmple_mul (B i) f)] with n hn
  obtain ⟨a, J, ha, snc⟩ := general_sections hD
    (B := fun p : κ × Fin (d + 1) => A ^ n * B p.1) (fun p => hn p.1)
  refine ⟨a, J, fun i => ?_, fun p => (ha p).2, snc⟩
  have inj : Function.Injective (fun j : Fin (d + 1) => (i, j)) :=
    fun _ _ h => congrArg Prod.snd h
  have hJ : f.SNC (fun j => J (i, j)) := (snc.restrict Sum.inl_injective).restrict inj
  exact snc_generates hJ (fun x => Nat.lt_succ_of_le (hdim x))
    (fun j => (ha (i, j)).1) (fun j => (ha (i, j)).2.1)

#print axioms snc_generates
#print axioms general_cover
#print axioms general_twisted_covers
end Q478.Power60
