import TestHigher52Plucker

/-! The divided planes are the actual saturated image after base change.
First show that every source vector lies in the plane and that a single
nonzero scalar carries the whole plane back into the image. -/
noncomputable section
open Function Module OAI.NumberTheory.Transcendence
open scoped Matrix
namespace Positive.Active.Deng.Higher52
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {R A V W D : Type} [CommRing R] [CommRing A] [IsDomain A]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module A W]
    [AddCommGroup D] {r : ℕ} {σ : R →+* A} {i : V → W}

/-- `w` is a retract, not just an independent tuple. -/
def proj (w : Fin r → W) (e : Fin r → Dual A W) : W →ₗ[A] W :=
  ∑ k, (e k).smulRight (w k)

omit [IsDomain A] in
theorem proj_apply (w : Fin r → W) (e : Fin r → Dual A W) (x : W) :
    proj w e x = ∑ k, e k x • w k := by
  simp only [proj,LinearMap.sum_apply,LinearMap.smulRight_apply]

variable [Free R V] [Module.Finite R V]

/-- For every original tuple with nonzero pivot, recover all its rows,
and express the frame times the pivot as linear combinations of these rows. -/
theorem row_recovery (h : IsBC σ i) (ℓ : Fin r → Dual R V) (w : Fin r → W)
    (hw : ∀ k l, evBC h (ℓ l) (w k) = if k = l then 1 else 0)
    (v : Fin r → W) (M : Matrix (Fin r) (Fin r) A)
    (hm : ∀ k l, M k l = evBC h (ℓ l) (v k)) (hn : M.det ≠ 0)
    (he : ∀ g : Fin r → Dual R V, (Matrix.of fun k l ↦ evBC h (g l) (v k)).det =
      M.det * (Matrix.of fun k l ↦ evBC h (g l) (w k)).det) :
    (∀ k, proj w (evBC h ∘ ℓ) (v k) = v k) ∧
    ∀ l, M.det • w l = ∑ k, M.adjugate l k • v k := by
  let col (u : Fin r → W) (x : Dual R V) := fun k ↦ evBC h x (u k)
  have hc (x : Dual R V) : M.det • col w x = M.cramer (col v x) := by
    ext l
    have hv : M.updateCol l (col v x) = Matrix.of fun a b ↦ evBC h (update ℓ l x b) (v a) := by
      ext a b
      by_cases e : b = l
      · subst b; simp [col]
      · simp [e,hm]
    have hw' : (1 : Matrix (Fin r) (Fin r) A).updateCol l (col w x) =
        Matrix.of fun a b ↦ evBC h (update ℓ l x b) (w a) := by
      ext a b
      by_cases e : b = l
      · subst b; simp [col]
      · simp [e,hw,Matrix.one_apply]
    rw [Matrix.cramer_apply,hv,he,← hw',← Matrix.cramer_apply,Matrix.cramer_one]
    rfl
  constructor
  · intro k
    apply sub_eq_zero.mp
    apply evBC_ext h
    intro x
    rw [map_sub,sub_eq_zero,proj_apply,map_sum]
    simp only [map_smul,smul_eq_mul,comp_apply,← hm]
    apply mul_left_cancel₀ hn
    change M.det • (M *ᵥ col w x) k = M.det • col v x k
    rw [← Pi.smul_apply,← Matrix.mulVec_smul,hc,Matrix.mulVec_cramer]
    rfl
  · intro l
    apply sub_eq_zero.mp
    apply evBC_ext h
    intro x
    rw [map_sub,sub_eq_zero,map_smul,map_sum]
    simp only [map_smul,smul_eq_mul]
    have hcr := hc x
    rw [Matrix.cramer_eq_adjugate_mulVec] at hcr
    exact congrFun hcr l

/-- No generic-rank assumption on a new sheaf: rows in a singular tuple
are handled by adding just one row from the good tuple. -/
theorem span_control (h : IsBC σ i) (ℓ : Fin r → Dual R V) (w : Fin r → W)
    (hw : ∀ k l, evBC h (ℓ l) (w k) = if k = l then 1 else 0)
    (α : D →+ W) (hr : 0 < r)
    (hn : ∃ v : Fin r → D, (Matrix.of fun k l ↦ evBC h (ℓ l) (α (v k))).det ≠ 0)
    (he : ∀ (v : Fin r → D) (g : Fin r → Dual R V),
      (Matrix.of fun k l ↦ evBC h (g l) (α (v k))).det =
      (Matrix.of fun k l ↦ evBC h (ℓ l) (α (v k))).det *
        (Matrix.of fun k l ↦ evBC h (g l) (w k)).det) :
    (∀ u, proj w (evBC h ∘ ℓ) (α u) = α u) ∧
    ∃ (a : A) (v : Fin r → D) (m : Matrix (Fin r) (Fin r) A), a ≠ 0 ∧
      ∀ l, a • w l = ∑ k, m l k • α (v k) := by
  let M (v : Fin r → D) := Matrix.of fun k l ↦ evBC h (ℓ l) (α (v k))
  have H (v) (hv : (M v).det ≠ 0) := row_recovery h ℓ w hw (α ∘ v) (M v) (fun _ _ ↦ rfl) hv (he v)
  obtain ⟨v,hv⟩ := hn
  refine ⟨?_,(M v).det,v,(M v).adjugate,hv,(H v hv).2⟩
  intro u
  let b : Fin r := ⟨0,hr⟩
  have aux (d : D) (hd : (M (update v b d)).det ≠ 0) : proj w (evBC h ∘ ℓ) (α d) = α d := by
    simpa only [comp_apply,update_self] using (H _ hd).1 b
  by_cases hu : (M (update v b u)).det ≠ 0
  · exact aux u hu
  have hu' : (M (update v b (u + v b))).det ≠ 0 := by
    have e (d : D) : M (update v b d) = (M v).updateRow b (fun l ↦ evBC h (ℓ l) (α d)) := by
      ext a l
      by_cases h' : a = b
      · subst a; simp [M]
      · simp [M,h']
    have e' : (fun l ↦ evBC h (ℓ l) (α (u + v b))) =
        (fun l ↦ evBC h (ℓ l) (α u)) + M v b := by ext l; simp [M]
    rw [e,e',Matrix.det_updateRow_add,← e,not_ne_iff.mp hu,zero_add,Matrix.updateRow_eq_self]
    exact hv
  have e := aux (u + v b) hu'
  simp only [map_add] at e
  exact add_right_cancel (e.trans (congrArg (α u + ·) ((H _ hv).1 b).symm))

#print axioms span_control
end Positive.Active.Deng.Higher52
end
