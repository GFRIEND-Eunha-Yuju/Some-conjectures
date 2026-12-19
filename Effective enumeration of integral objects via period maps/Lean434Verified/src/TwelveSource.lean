import TwelveJoint

/-!
# Example 5.2. Recover the output from the source object

The last two sentences of Example 5.2 (paper.txt, lines 561–563) count the
essential image and give equations. Definition 1.1 (lines 49–53) asks for
atlas points with Galois descent arrows. Here we test these arrows directly
on the input functor over the common splitting field of `Output.galois_output`.

Source audit, with names relative to `Q478.Twelve`.
* Lines 549–558. `TwelvePeriodStack.special_card` and `TwelveJoint.extends_iff_period`
  identify the three eligible parameters at j = 1728 with the twist test.
* Lines 559–563. `TwelveStack.four_torsors`, `TwelveGeneric.twelve_generic` and
  `TwelveJoint.twelve_by_generic_period` count the essential image. In
  `TwelvePeriodStack.Output`, `galois_output` constructs the representatives
  over L and `compatible_iff` separates their descent classes.
* The new comparison `realized_iff` allows arbitrary candidate arrow families.
  `twelve_source` counts all families realized by extendible objects over this L.
  The affine test `eligible_iff_output` applies before choosing an extension.
  A bare `GenericAction` has no torsor laws, so `realized_iff` uses `Extendible`.
  These are statements for this example in the existing functor model. They
  require no Hypothesis 2.1 and do not implement the general algorithm of §5.
-/

noncomputable section
namespace Q478.Twelve.TwelveSource

open TwelveStack TwelveGeneric TwelvePeriodStack TwelvePeriodStack.Output QuadraticAlgebra

set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false

local instance : Algebra DyadicInt L := Algebra.compHom L (algebraMap DyadicInt ℚ)
local instance : Compat DyadicInt ℚ L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

/-- The actual arrow acts on a frame of the input, with no identification
of the input with a Kummer equation in the test. -/
def Transports (p : AffineEntry) (P : GenericAction) (v : P.obj L) : Prop :=
  ∀ σ : G, P.act (descentArrow p σ ω) (by rw [arrow_sign, Output.sign_sq]) v = P.map σ.toAlgHom v

def Reads (p : AffineEntry) (Y : GenericPair) : Prop :=
  (algebraMap ℚ L).comp Y.1.toRingHom = point p ∧ ∃ v : Y.2.obj L, Transports p Y.2 v

theorem transport_iff (p : AffineEntry) {P Q : GenericAction} (e : GenericIso P Q)
    (v : P.obj L) : Transports p Q (e.app L v) ↔ Transports p P v := by
  unfold Transports
  apply forall_congr'
  intro σ
  rw [← e.equivariant, ← e.natural, Equiv.apply_eq_iff_eq]

theorem reads_of_same (p : AffineEntry) {X Y : GenericPair} (h : Same X Y)
    (r : Reads p X) : Reads p Y := by
  obtain ⟨ht, ⟨e⟩⟩ := h
  obtain ⟨hb, v, hv⟩ := r
  exact ⟨by rw [← ht]; exact hb, e.app L v, (transport_iff p e v).mpr hv⟩

theorem reads_listed (p : AffineEntry) : Reads p (affine (listedAffinePair p).val) := by
  refine ⟨rfl, frame p, ?_⟩
  intro σ
  simp only [arrow_sign]
  exact translates p σ

/-- If the output character moves a square root of `a` to its
conjugates, its quotient with the listed root descends to the ground field. -/
theorem square_of_character (p : AffineEntry) {a : ℚ} (x : L)
    (hx : x ^ 2 = algebraMap ℚ L a) (ht : ∀ σ : G, Output.sign p σ * x = σ x) :
    IsSquare (p.val.2 / a) := by
  let := galois
  have fix (σ : G) : σ (z p / x) = z p / x := by
    have hs : Output.sign p σ ≠ 0 := by
      intro e
      have h := Output.sign_sq p σ
      rw [e, zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
      exact zero_ne_one h
    rw [map_div₀, ← sign_mul, ← ht, mul_div_mul_left _ _ hs]
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := ℚ) (z p / x)).mpr fix
  refine ⟨b, (algebraMap ℚ L).injective ?_⟩
  rw [map_div₀, map_mul, hb, ← sq, div_pow, z_sq, hx]

/-- The input torsor is arbitrary. Its rational Kummer model is obtained
from the torsor laws over the PID ℚ. Its square class is then forced by one
frame satisfying the listed descent equations. -/
theorem model_of_transport (p : AffineEntry) {B : Type} [CommRing B] [Algebra ℚ B]
    (P : AffineMuTwoTorsor ℚ B) (v : B →ₐ[ℚ] L) (hv : Transports p (points P) v) :
    P.HasModel p.val.2 := by
  obtain ⟨a, ha⟩ := P.exists_model
  apply (P.hasModel_iff ha _).mpr
  apply (kummerIso_iff_isSquare_div _ _
    (affine_twelve_classes.2.2.1 p.val p.property).2.2.choose.ne_zero a.ne_zero).mpr
  obtain ⟨e, he⟩ := ha
  let f := v.comp e.toAlgHom
  apply square_of_character p (a := a) (f ω)
  · rw [← map_pow, kummer_omega_sq, AlgHom.commutes]
  · intro σ
    have ht : P.act (Output.sign p σ) (Output.sign_sq p σ) v = σ.toAlgHom.comp v := by
      simpa only [arrow_sign, points] using hv σ
    have h := he L (Output.sign p σ) (Output.sign_sq p σ) v
    rw [ht] at h
    exact (muTwoAct_omega _ (Output.sign_sq p σ) f).symm.trans
      (DFunLike.congr_fun h.symm ω)

/-- A test over just one finite Galois field detects rational equivariant
isomorphism to a row, with no eligibility hypothesis on the affine input. -/
theorem reads_affine_iff (p : AffineEntry) (Y : RationalAffinePair) :
    Reads p (affine Y) ↔ (listedAffinePair p).val.IsIso Y := by
  constructor
  · rintro ⟨hb, v, hv⟩
    refine ⟨rational_legendre_point_ext ((algebraMap ℚ L).injective
      (DFunLike.congr_fun hb.symm legendreCoord)), ?_⟩
    exact model_of_transport p Y.torsor v hv
  · intro h
    exact reads_of_same p ((affine_iso_iff _ _).mpr h) (reads_listed p)

theorem eligible_iff_unique_output (Y : RationalAffinePair) :
    Y.Eligible ↔ ∃! p : AffineEntry, Reads p (affine Y) :=
  Y.eligible_iff.trans (existsUnique_congr fun p ↦ (reads_affine_iff p Y).symm)

/-- In the essential image, the same finite test works even when the
input is given only as a functor. -/
theorem reads_iff_same (p : AffineEntry) (Y : GenericPair) (hy : Extends Y) :
    Reads p Y ↔ Same (fibre (entry p)) Y := by
  constructor
  · intro r
    obtain ⟨q, hq, _⟩ := (extends_iff_unique Y).mp hy
    have h := same_equivalence.trans (same_equivalence.symm hq) (row_affine q)
    have hi := (reads_affine_iff p _).mp (reads_of_same p h r)
    exact same_equivalence.trans (row_affine p)
      (same_equivalence.trans ((affine_iso_iff _ _).mpr hi) (same_equivalence.symm h))
  · intro h
    exact reads_of_same p (same_equivalence.trans (same_equivalence.symm (row_affine p)) h)
      (reads_listed p)

theorem unique_output (Y : Extendible) : ∃! p : AffineEntry, Reads p Y.val :=
  (existsUnique_congr fun p ↦ reads_iff_same p Y.val Y.property).mpr
    ((extends_iff_unique Y.val).mp Y.property)

/-- Existence alone suffices. The finite test does not ask for uniqueness,
an integral lift or a rational equivariant isomorphism. -/
theorem eligible_iff_output (Y : RationalAffinePair) :
    Y.Eligible ↔ ∃ p : AffineEntry, Reads p (affine Y) := by
  constructor
  · exact fun h ↦ ((eligible_iff_unique_output Y).mp h).exists
  · rintro ⟨p, hp⟩
    exact (affine_extends_iff Y).mp ⟨entry p, same_equivalence.trans (row_affine p)
      ((affine_iso_iff _ _).mpr ((reads_affine_iff p Y).mp hp))⟩

/-- All changes of frame over L are by elements of μ₂(L), fixed by G. -/
theorem change_frame (p : AffineEntry) {B : Type} [CommRing B] [Algebra ℚ B]
    (P : AffineMuTwoTorsor ℚ B) (v w : B →ₐ[ℚ] L) (hv : Transports p (points P) v) :
    Transports p (points P) w := by
  obtain ⟨u, ⟨hu, rfl⟩, _⟩ := P.principal v w
  intro σ
  have fix : σ.toAlgHom u = u := by
    rcases sq_eq_one_iff.mp hu with e | e <;> simp only [e, map_neg, map_one]
  have ht := hv σ
  simp only [points] at ht ⊢
  rw [P.natural, ← ht, ← P.mul, ← P.mul]
  simp only [fix, mul_comm]

theorem all_frames (p : AffineEntry) (Y : Extendible) (h : Reads p Y.val)
    (w : Y.val.2.obj L) : Transports p Y.val.2 w := by
  have hi := same_equivalence.trans (same_equivalence.symm (row_affine p))
    ((reads_iff_same p Y.val Y.property).mp h)
  obtain ⟨e⟩ := hi.2
  obtain ⟨v, rfl⟩ := (e.app L).surjective w
  apply (transport_iff p e v).mpr
  obtain ⟨w, hw⟩ := (reads_listed p).2
  exact change_frame p (listedAffinePair p).val.torsor w v hw

/-- The concrete set of atlas points with their entire family of arrows. -/
abbrev Outputs := Set.range (fun p : AffineEntry ↦ (point p, descentArrow p))

def outputEquiv : TwelveGeneric.Classes ≃ Outputs :=
  (Equiv.ofBijective TwelveGeneric.listed listed_bijective).symm.trans
    (Equiv.ofInjective _ output_injective)

theorem output_listed (p : AffineEntry) :
    (outputEquiv (TwelveGeneric.listed p)).val = (point p, descentArrow p) := by
  let e := Equiv.ofBijective TwelveGeneric.listed listed_bijective
  change (Equiv.ofInjective _ output_injective (e.symm (e p))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The equivalence computes the descent data read on the original functor. -/
theorem output_spec (Y : Extendible) (p : AffineEntry) :
    (outputEquiv (classOf Y)).val = (point p, descentArrow p) ↔ Reads p Y.val := by
  rw [reads_iff_same p Y.val Y.property, ← output_listed p]
  constructor
  · intro h
    exact Quotient.exact (show TwelveGeneric.listed p = classOf Y from
      outputEquiv.injective (Subtype.ext h.symm))
  · intro h
    exact congrArg (fun c ↦ (outputEquiv c).val)
      (show TwelveGeneric.listed p = classOf Y from Quotient.sound h).symm

theorem twelve_outputs : Nat.card Outputs = 12 :=
  (Nat.card_congr outputEquiv.symm).trans TwelveJoint.twelve_by_generic_period

/-- Directly recover the class of every integral presentation from the
finite Galois test on an arbitrary rational affine input. -/
theorem reads_iff_presentations (p : AffineEntry) (Y : RationalAffinePair) :
    Reads p (affine Y) ↔ ∀ P : TwelveDescent.Presentation,
      TwelveJoint.Realizes P (affine Y) ↔ TwelveDescent.classOf P = TwelveDescent.listed p := by
  rw [← TwelveJoint.row_iff_presentations, reads_affine_iff, ← affine_iso_iff]
  exact ⟨fun h ↦ same_equivalence.trans (row_affine p) h,
    fun h ↦ same_equivalence.trans (same_equivalence.symm (row_affine p)) h⟩

/-! ## Arbitrary candidate descent arrows, without a row in the definition -/

abbrev LArrow := KummerAlg (1 : LegendreRing) →+* L
abbrev Data := (LegendreRing →+* L) × (G → LArrow)

theorem arrow_square (r : LArrow) : r ω ^ 2 = 1 := by
  rw [← map_pow, kummer_omega_sq, map_one, map_one]

/-- Only test the base and the action on a single frame. No cocycle or
membership in the list is assumed of the proposed family of ring maps. -/
def Realized (Y : GenericPair) (d : Data) : Prop :=
  (algebraMap ℚ L).comp Y.1.toRingHom = d.1 ∧
    ∃ v : Y.2.obj L, ∀ σ : G,
      (d.2 σ).comp (algebraMap LegendreRing _) = d.1 ∧
      Y.2.act (d.2 σ ω) (arrow_square _) v = Y.2.map σ.toAlgHom v

private theorem arrow_eq {r s : LArrow}
    (h : r.comp (algebraMap LegendreRing _) = s.comp (algebraMap LegendreRing _))
    (k : r ω = s ω) : r = s := by
  let := (r.comp (algebraMap LegendreRing _)).toAlgebra
  let f : KummerAlg (1 : LegendreRing) →ₐ[LegendreRing] L := ⟨r, fun _ ↦ rfl⟩
  let g : KummerAlg (1 : LegendreRing) →ₐ[LegendreRing] L :=
    ⟨s, fun a ↦ DFunLike.congr_fun h.symm a⟩
  exact congrArg AlgHom.toRingHom (show f = g from QuadraticAlgebra.algHom_ext k)

private theorem free (Y : Extendible) (v w : Y.val.2.obj L)
    {a b : L} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1)
    (fa : Y.val.2.act a ha v = w) (fb : Y.val.2.act b hb v = w) : a = b := by
  obtain ⟨p, hp, _⟩ := (extends_iff_unique Y.val).mp Y.property
  obtain ⟨e⟩ := (same_equivalence.trans (same_equivalence.symm hp) (row_affine p)).2
  apply ((listedAffinePair p).val.torsor.principal (e.app L v) (e.app L w)).unique
  · exact ⟨ha, (e.equivariant a ha v).symm.trans (congrArg (e.app L) fa)⟩
  · exact ⟨hb, (e.equivariant b hb v).symm.trans (congrArg (e.app L) fb)⟩

/-- Even among arbitrary proposed families, each source object realizes
precisely the output of its generic isomorphism class, as actual ring maps. -/
theorem realized_iff (Y : Extendible) (d : Data) :
    Realized Y.val d ↔ (outputEquiv (classOf Y)).val = d := by
  obtain ⟨p, hp, _⟩ := unique_output Y
  rw [(output_spec Y p).mpr hp]
  constructor
  · rintro ⟨hb, v, hv⟩
    have h : point p = d.1 := hp.1.symm.trans hb
    refine Prod.ext h (funext fun σ ↦ ?_)
    apply arrow_eq ((arrow_base p σ).trans (h.trans (hv σ).1.symm))
    exact free Y v _ (arrow_square _) (arrow_square _) (all_frames p Y hp v σ) (hv σ).2
  · rintro rfl
    obtain ⟨ht, v, hv⟩ := hp
    exact ⟨ht, v, fun σ ↦ ⟨arrow_base p σ, hv σ⟩⟩

/-- The left side refers only to the source and the action test. -/
theorem realized_range : {d : Data | ∃ Y : Extendible, Realized Y.val d} =
    Set.range (fun p : AffineEntry ↦ (point p, descentArrow p)) := by
  ext d
  constructor
  · rintro ⟨Y, hy⟩
    rw [← (realized_iff Y d).mp hy]
    exact (outputEquiv (classOf Y)).property
  · rintro ⟨p, rfl⟩
    let Y : Extendible := ⟨fibre (entry p), entry p, same_equivalence.refl _⟩
    exact ⟨Y, (realized_iff Y _).mpr (output_listed p)⟩

/-- Count all data that can be read on an eligible source over the fixed
field L. The set being counted makes no reference to the twelve rows. -/
theorem twelve_source : Nat.card {d : Data | ∃ Y : Extendible, Realized Y.val d} = 12 := by
  rw [realized_range]
  exact twelve_outputs

/-- Sharing concrete output data detects isomorphism on all rational tests. -/
theorem same_iff_common_output (X Y : Extendible) :
    Same X.val Y.val ↔ ∃ d : Data, Realized X.val d ∧ Realized Y.val d := by
  constructor
  · intro h
    have he : classOf X = classOf Y := Quotient.sound h
    exact ⟨_, (realized_iff X _).mpr rfl,
      (realized_iff Y _).mpr (congrArg (fun c ↦ (outputEquiv c).val) he.symm)⟩
  · rintro ⟨d, hx, hy⟩
    have he := ((realized_iff X d).mp hx).trans ((realized_iff Y d).mp hy).symm
    exact Quotient.exact (show classOf X = classOf Y from outputEquiv.injective (Subtype.ext he))

/-- The cocycle law follows from the source test for an arbitrary family. -/
theorem realized_cocycle (Y : Extendible) (d : Data) (h : Realized Y.val d) (σ τ : G) :
    d.2 (σ * τ) ω = d.2 σ ω * σ (d.2 τ ω) := by
  have hd : d ∈ {d : Data | ∃ X : Extendible, Realized X.val d} := ⟨Y, h⟩
  rw [realized_range] at hd
  obtain ⟨p, rfl⟩ := hd
  simp only [arrow_sign, Output.cocycle]

#print axioms same_iff_common_output
#print axioms realized_cocycle
#print axioms reads_affine_iff
#print axioms eligible_iff_output
#print axioms eligible_iff_unique_output
#print axioms unique_output
#print axioms all_frames
#print axioms output_spec
#print axioms reads_iff_presentations
#print axioms realized_iff
#print axioms twelve_source

end Q478.Twelve.TwelveSource
