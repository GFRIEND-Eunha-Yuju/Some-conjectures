import Q473.CountBridge.SchemeHeightGrowth
import Q473.HeightBridge.GenericDifferentials
import Q473.HeightBridge.Transition

/-! The canonical line atlas from unit logarithmic frames in the stalks. -/

open AlgebraicGeometry Module Q473.Height

namespace Q473.CountBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {A : Type*}

/-- Both the units and their basis live over a single rational algebra
structure on the stalk. -/
def StalkDlogAt (X : Scheme.{0}) [IsIntegral X] (x : X)
    (f : Fin (n+1) → X.functionField) : Prop :=
  ∃ _ : Algebra ℚ (X.presheaf.stalk x),
    ∃ (u : Fin (n+1) → (X.presheaf.stalk x)ˣ)
      (B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ]),
    (∀ i, algebraMap (X.presheaf.stalk x) X.functionField (u i : X.presheaf.stalk x) = f i) ∧
    ∀ i, B i = (↑((u i)⁻¹) : X.presheaf.stalk x) •
      KaehlerDifferential.D ℚ (X.presheaf.stalk x) (u i : X.presheaf.stalk x)

variable {X : Scheme.{0}} [IsIntegral X] [CharZero X.functionField]

theorem StalkDlogAt.germ {x : X} {f : Fin (n+1) → X.functionField}
    (h : StalkDlogAt X x f) (i : Fin (n+1)) :
    f i ∈ ChartRings.stalkRing X x ∧ (f i)⁻¹ ∈ ChartRings.stalkRing X x := by
  obtain ⟨_, u, _, hu, _⟩ := h
  refine ⟨⟨u i, hu i⟩, ⟨↑((u i)⁻¹), ?_⟩⟩
  apply eq_inv_of_mul_eq_one_left
  rw [← hu i, ← map_mul, Units.inv_mul, map_one]

theorem StalkDlogAt.frame {x : X} {f : Fin (n+1) → X.functionField}
    (h : StalkDlogAt X x f) :
    ∃ B : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄ℚ],
      ∀ i, KaehlerDifferential.D ℚ X.functionField (f i) = B i := by
  obtain ⟨hQ, u, B, hu, hb⟩ := h
  refine ⟨genericDifferentialBasis X.functionField (B.unitsSMul u), fun i => ?_⟩
  rw [← hu i]
  exact generic_derivative_basis X.functionField u B hb i

theorem StalkDlogAt.mapped {x : X} {f : Fin (n+1) → X.functionField}
    (h : StalkDlogAt X x f) :
    ∃ _ : Algebra ℚ (X.presheaf.stalk x),
      ∃ B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ],
        ∀ i, KaehlerDifferential.map ℚ ℚ (X.presheaf.stalk x) X.functionField (B i) =
          (f i)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f i) := by
  obtain ⟨hQ, u, B, hu, hb⟩ := h
  refine ⟨hQ, B, fun i => ?_⟩
  have hinv : algebraMap (X.presheaf.stalk x) X.functionField
      (↑((u i)⁻¹) : X.presheaf.stalk x) = (f i)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hu i, ← map_mul, Units.inv_mul, map_one]
  rw [hb, map_smul, KaehlerDifferential.map_D, ← algebraMap_smul X.functionField, hinv, hu]

/-- Both rational algebra structures on a given stalk coincide. Hence
the two local bases can be compared before passage to the generic point. -/
private theorem ratio_mem_stalk {x : X}
    (β : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄ℚ])
    {y z : X.functionField} (hz : z ≠ 0)
    (hy' : ∃ _ : Algebra ℚ (X.presheaf.stalk x),
      ∃ B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ],
        y = β.det (fun i => KaehlerDifferential.map ℚ ℚ
          (X.presheaf.stalk x) X.functionField (B i)))
    (hz' : ∃ _ : Algebra ℚ (X.presheaf.stalk x),
      ∃ B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ],
        z = β.det (fun i => KaehlerDifferential.map ℚ ℚ
          (X.presheaf.stalk x) X.functionField (B i))) :
    y / z ∈ ChartRings.stalkRing X x := by
  obtain ⟨a, B, hB⟩ := hy'
  obtain ⟨a', C, hC⟩ := hz'
  have he : a' = a := Subsingleton.elim _ _
  subst a'
  rw [hC] at hz
  rw [hB, hC]
  have hlinear : ∀ (r : X.presheaf.stalk x) (ω : Ω[X.presheaf.stalk x⁄ℚ]),
      KaehlerDifferential.map ℚ ℚ (X.presheaf.stalk x) X.functionField (r • ω) =
        algebraMap (X.presheaf.stalk x) X.functionField r •
          KaehlerDifferential.map ℚ ℚ (X.presheaf.stalk x) X.functionField ω := by
    intro r ω
    rw [map_smul, algebraMap_smul]
  obtain ⟨r, _, hr⟩ := frame_transition_isUnit (algebraMap (X.presheaf.stalk x) X.functionField)
    (KaehlerDifferential.map ℚ ℚ (X.presheaf.stalk x) X.functionField).toAddMonoidHom
    hlinear β B C hz
  exact ⟨r, hr⟩

variable [Algebra k X.functionField]

theorem schemeHeightFrames
    (b : Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄k])
    (opens : A → Set X) (hne : ∀ a, (opens a).Nonempty)
    (constants : ∀ x c, algebraMap k X.functionField c ∈ ChartRings.stalkRing X x)
    (H : A → X.functionField) (H_ne : ∀ a, H a ≠ 0)
    (H_unit : ∀ a c,
      H a / H c ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants opens a c ∧
      H c / H a ∈ ChartRings.overlap k (ChartRings.stalkRing X) constants opens a c)
    (f : A → Fin (n+1) → X.functionField)
    (h : ∀ a, ∀ x ∈ opens a, StalkDlogAt X x (f a)) :
    ∃ (L : LineAtlas k X.functionField A)
      (frame : A → Basis (Fin (n+1)) X.functionField Ω[X.functionField⁄ℚ]),
      L.chart = ChartRings.chart k (ChartRings.stalkRing X) constants opens ∧
      L.overlap = ChartRings.overlap k (ChartRings.stalkRing X) constants opens ∧
      L.H = H ∧
      (∀ a, L.J a = (b.map (absoluteDifferentials k X.functionField)).det
        (fun j => (f a j)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a j))) ∧
      (∀ a y, (∀ x ∈ opens a, y ∈ ChartRings.stalkRing X x) → y ∈ L.chart a) ∧
      StalkFrame (X := X) b L opens ∧
      (∀ a i, KaehlerDifferential.D ℚ X.functionField (f a i) = frame a i) ∧
      ∀ a i, f a i ∈ L.chart a ∧ (f a i)⁻¹ ∈ L.chart a := by
  classical
  let β := b.map (absoluteDifferentials k X.functionField)
  let J (a : A) := β.det (fun i => (f a i)⁻¹ • KaehlerDifferential.D ℚ X.functionField (f a i))
  choose frame hd using fun a => (h a (hne a).choose (hne a).choose_spec).frame
  have hJ (a : A) : J a ≠ 0 := by
    simpa only [J, map_zero, add_zero] using
      dlog_frame_det β (frame a) (f a) (hd a) (fun _ => 0)
  have localBasis (a : A) (x : X) (hx : x ∈ opens a) :
      ∃ _ : Algebra ℚ (X.presheaf.stalk x),
        ∃ B : Basis (Fin (n+1)) (X.presheaf.stalk x) Ω[X.presheaf.stalk x⁄ℚ],
          J a = β.det (fun i => KaehlerDifferential.map ℚ ℚ
            (X.presheaf.stalk x) X.functionField (B i)) := by
    obtain ⟨hQ, B, hB⟩ := (h a x hx).mapped
    exact ⟨hQ, B, congrArg β.det (funext hB).symm⟩
  let L : LineAtlas k X.functionField A := {
    chart := ChartRings.chart k (ChartRings.stalkRing X) constants opens
    overlap := ChartRings.overlap k (ChartRings.stalkRing X) constants opens
    left := ChartRings.left k (ChartRings.stalkRing X) constants opens
    right := ChartRings.right k (ChartRings.stalkRing X) constants opens
    J := J
    H := H
    J_ne := hJ
    H_ne := H_ne
    J_unit := fun a c =>
      ⟨fun x hx => ratio_mem_stalk (x := x) β (hJ c)
          (localBasis a x hx.1) (localBasis c x hx.2),
        fun x hx => ratio_mem_stalk (x := x) β (hJ a)
          (localBasis c x hx.2) (localBasis a x hx.1)⟩
    H_unit := H_unit }
  refine ⟨L, frame, rfl, rfl, rfl, fun _ => rfl, fun _ _ hreg => hreg, localBasis, hd, ?_⟩
  intro a i
  exact ⟨fun x hx => ((h a x hx).germ i).1, fun x hx => ((h a x hx).germ i).2⟩

end Q473.CountBridge
