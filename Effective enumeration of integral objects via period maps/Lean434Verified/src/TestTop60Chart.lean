import TestTop60Equations

/-! A simultaneous SNC coordinate calculation. The determinant of ordinary
to logarithmic top forms cuts out the scheme-theoretic boundary. -/
noncomputable section
namespace Q478.Top60
open AlgebraicGeometry CategoryTheory Function OAI.NumberTheory.Transcendence
open Module
set_option autoImplicit false
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3500

variable {K : Type} [Field K] (B : SNC K) {d : ℕ}
abbrev plainFam := (LogFam.ofSFT (Sp K)).obj B.bar

lemma omega_dx (x : B.bar.X) (r : B.bar.X.Os x) :
    (B.logForget.allows x).omegaMap (((plainFam B).diff.stalk x).dx r) =
      (B.family.diff.stalk x).dx r := by
  refine ((B.logForget.allows x).omegaMap_dx r).trans ?_
  exact congrArg (B.family.diff.stalk x).dx (DFunLike.congr_fun (Scheme.Hom.id_mapOs x) r)

/-- Simultaneous primitive generators with their exact comparison factor.
Only those components containing `x` enter the local coordinate calculation. -/
theorem log_determinant (x : B.bar.X) (hd : B.bar.π.rdim x = d) :
    ∃ (v : plainForms B d x) (w : logForms B d x) (t : B.bar.X.Os x),
      Bijective (fun r : B.bar.X.Os x ↦ r • v) ∧ Bijective (fun r : B.bar.X.Os x ↦ r • w) ∧
      toLog B d x v = t • w ∧ (boundaryIdeal B).stalk x = Ideal.span {t} := by
  let : LogSch.DivisorFacts := LogSch.DivisorFacts.assemblyStep
  let ι := Scheme.Hom.active x B.D
  let ft : Fintype (Scheme.Hom.active x B.D) := Fintype.ofFinite _
  choose z hz using fun i : ι ↦ B.boundary.exists_generates x i.val
  let t : ι → B.bar.X.Os x := B.family.total.α x ∘ z
  have ht (i : ι) : (B.D i.val).stalk x = Ideal.span {t i} := hz i
  have hfree := B.boundary.free_active z hz
  obtain ⟨y,cy⟩ := ((B.snc.sncAt x).coord_of_gens ht).exists_chart
  let e := Finite.equivFinOfCardEq (cy.rdim.symm.trans hd)
  have hs := LogSch.unitsMap_strict B.bar.π x
  have htr := LogSch.trivialAt_units (Sp K) (B.bar.π x)
  let b := (plainFam B).strictBasis hs cy
  let c := B.family.freeBasis htr hfree cy
  let m : ι ⊕ Fin (B.bar.π.rdim x - Nat.card ι) → B.bar.X.Os x := Sum.elim t (fun _ ↦ 1)
  have hmc (j) : (B.logForget.allows x).omegaMap (b j) = m j • c j := by
    rw [show b j = _ from (plainFam B).strictBasis_apply hs cy j, omega_dx,
        show c j = _ from B.family.freeBasis_apply htr hfree cy j]
    cases j with
    | inl i => exact (B.family.diff.stalk x).dx_α (z i)
    | inr i => exact (one_smul _ _).symm
  have he : (B.logForget.allows x).omegaMap ∘ (b.reindex e) =
      fun i ↦ m (e.symm i) • c.reindex e i := by
    funext i
    exact (congrArg (B.logForget.allows x).omegaMap (b.reindex_apply e i)).trans
      ((hmc _).trans (congrArg (m (e.symm i) • ·) (c.reindex_apply e i).symm))
  refine ⟨_, _, ∏ i, t i, top_generator _ (b.reindex e), top_generator _ (c.reindex e),
    ?_, boundary_stalk B x t ht⟩
  rw [toLog_wedge, he, AlternatingMap.map_smul_univ, e.symm.prod_comp m, Fintype.prod_sum_type]
  simp [m]
  congr 1

/-- The local image is exactly the Cartier ideal times the logarithmic top
piece. In smaller dimension both pieces vanish. -/
theorem toLog_image (x : B.bar.X) (hd : B.bar.π.rdim x ≤ d)
    {a : B.bar.X.Os x} (ha : (boundaryIdeal B).stalk x = Ideal.span {a}) :
    Injective (toLog B d x) ∧ Injective (fun y : logForms B d x ↦ a • y) ∧
      ∀ z : logForms B d x, (∃ u, toLog B d x u = z) ↔ ∃ y : logForms B d x, a • y = z := by
  rcases hd.eq_or_lt with hd | hd
  · obtain ⟨v,w,t,hv,hw,h,ht⟩ := log_determinant B x hd
    have pc := (boundary_cartier B).principal x
    exact axis_image hv hw (toLog B d x) h (pc.of_le_span ht.le) (pc.of_le_span ha.le)
      (ht.symm.trans ha)
  · let : LogSch.DivisorFacts := LogSch.DivisorFacts.assemblyStep
    have hi : (B.bar.π.rdim x : ℤ) < d := by exact_mod_cast hd
    have hp : Subsingleton (plainForms B d x) := (plainFam B).piece_subsingleton_of_strict
      (LogSch.unitsMap_strict B.bar.π x) (B.bar.π.smoothAt x) hi
    obtain ⟨b⟩ := (B.boundary.freeAt x).exists_basis
    have hl : Subsingleton (logForms B d x) :=
      (B.family.diff.stalk x).piece_subsingleton b (by rw [Nat.card_fin]; exact hi)
    exact ⟨injective_of_subsingleton _, injective_of_subsingleton _, fun _ ↦
      iff_of_true ⟨0, Subsingleton.elim _ _⟩ ⟨0, Subsingleton.elim _ _⟩⟩

end Q478.Top60
