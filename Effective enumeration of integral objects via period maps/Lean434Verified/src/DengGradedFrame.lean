import DengLocalMatrix
import HiggsGeneralFlag

/-! # Frames of the actual analytic subquotients of a filtration

The upper step is mapped into the lower step by `f`.  We work with the
sheaf cokernel `f.range.quotient`, not a separately chosen bundle of the
expected rank.  A single maximal minor of the inclusion on the complex
fibre at the centre suffices.  No frame of the quotient, splitting, or
rank condition on a neighbourhood is required as input. Alternatively,
independence after any semilinear readout suffices. We apply this to the
actual incidence extensions of the zero-weight lattice.
-/
noncomputable section
open Filter Topology Module AlgebraicGeometry CategoryTheory
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 6000
set_option synthInstance.maxHeartbeats 350000

namespace Positive.Active.Deng.GradedFrame
open BlockRead AlgebraicBlocks

section Algebra
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r d : ℕ}

/-- The first `r` rows after ordering a frame of the lower step. -/
def minor (b : Basis (Fin r ⊕ Fin d) R N) (v : Fin r → N) : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦ b.repr (v j) (.inl i)

/-- Keep precisely the complementary columns of `b`. A unit maximal minor
of the first columns suffices, including when either block is empty. -/
theorem adapted_of_minor (b : Basis (Fin r ⊕ Fin d) R N) (v : Fin r → N)
    (hu : IsUnit (minor b v).det) :
    ∃ a : Basis (Fin r ⊕ Fin d) R N, (∀ i, a (.inl i) = v i) ∧
      ∀ j, a (.inr j) = b (.inr j) := by
  let w := Sum.elim v (fun j ↦ b (.inr j))
  let C : Matrix (Fin d) (Fin r) R := Matrix.of fun i j ↦ b.repr (v j) (.inr i)
  have hm : b.toMatrix w = Matrix.fromBlocks (minor b v) 0 C 1 := by
    ext (i|i) (j|j)
    · rfl
    · simp [w, Basis.toMatrix_apply]
    · rfl
    · simp [w, Basis.toMatrix_apply, Finsupp.single_apply, Matrix.one_apply, eq_comm]
  have h : IsUnit (b.det w) := by
    rw [Basis.det_apply, hm, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]
    exact hu
  obtain ⟨hi, hs⟩ := b.is_basis_iff_det.mpr h
  exact ⟨Basis.mk hi hs.ge, fun i ↦ by simp [w], fun j ↦ by simp [w]⟩

/-- The complement in an adapted basis projects to a basis of the literal
module quotient. The inverse is computed by killing the left summand. -/
theorem quotient_basis (f : M →ₗ[R] N) (c : Basis (Fin r) R M)
    (b : Basis (Fin r ⊕ Fin d) R N) (h : ∀ i, b (.inl i) = f (c i)) :
    ∃ a : Basis (Fin d) R (N ⧸ f.range), ∀ j, a j = f.range.mkQ (b (.inr j)) := by
  let e : Basis (Fin d) R (Fin d →₀ R) := Finsupp.basisSingleOne
  let p := b.constr R (Sum.elim (fun _ ↦ 0) e)
  have hp : f.range ≤ LinearMap.ker p := by
    rw [LinearMap.range_le_ker_iff]
    apply c.ext
    intro i
    rw [LinearMap.comp_apply, ← h]
    exact b.constr_basis R _ _
  let π := f.range.liftQ p hp
  let σ := e.constr R (fun j ↦ f.range.mkQ (b (.inr j)))
  have hr (j : Fin d) : π (f.range.mkQ (b (.inr j))) = e j := by
    change p (b (.inr j)) = e j
    simp only [p, Basis.constr_basis, Sum.elim_inr]
  have hσ : π.comp σ = LinearMap.id := by
    apply e.ext
    intro j
    simp only [LinearMap.comp_apply, σ, Basis.constr_basis, hr, LinearMap.id_apply]
  have hπ : σ.comp π = LinearMap.id := by
    have he : (σ.comp π).comp f.range.mkQ = f.range.mkQ := by
      apply b.ext
      rintro (i|j)
      · have hz : f.range.mkQ (b (.inl i)) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, h]
          exact LinearMap.mem_range_self _ _
        rw [LinearMap.comp_apply, hz, map_zero]
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, hr]
        exact e.constr_basis R _ _
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := f.range.mkQ_surjective z
    exact LinearMap.congr_fun he v
  refine ⟨e.map (LinearEquiv.ofLinearMap σ π hπ hσ), fun j ↦ ?_⟩
  rw [Basis.map_apply]
  exact e.constr_basis R _ _

end Algebra

variable {Y : SchFT ℂ} {x : Y.ratPt} {r d : ℕ}
  {F E : ModSh.{0,0,0} (HolSheaf Y.ratPt)}
local notation "𝓐" => HolSheaf Y.ratPt

/-- The quotient is defined without using any hypotheses about frames. -/
abbrev grade (f : F.Hom E) : ModSh.{0,0,0} 𝓐 := f.range.quotient

/-- An adapted frame over one open. Only the two filtration steps appear
in the data. `v` consists of actual lifts, not quotient sections. -/
structure Frame (f : F.Hom E) (r d : ℕ) where
  U : Set Y.ratPt
  op : IsOpen U
  u : Fin r → F.Raw
  v : Fin d → E.Raw
  ru : ∀ i, F.RegOn U (u i)
  rv : ∀ j, E.RegOn U (v j)
  upper : ∀ y ∈ U, ∃ c : Basis (Fin r) (𝓐 y) (F y), ∀ i, c i = u i y
  lower : ∀ y ∈ U, ∃ b : Basis (Fin r ⊕ Fin d) (𝓐 y) (E y),
    (∀ i, b (.inl i) = f y (u i y)) ∧ ∀ j, b (.inr j) = v j y

namespace Frame
variable {f : F.Hom E} (A : Frame f r d)

/-- The projected columns of a genuine sheaf morphism. -/
def column (j : Fin d) : (grade f).Raw := f.range.mkQ.rawMap (A.v j)

theorem column_reg (j : Fin d) : (grade f).RegOn A.U (A.column j) :=
  f.range.mkQ.regOn (A.rv j)

theorem basis (y : Y.ratPt) (hy : y ∈ A.U) :
    ∃ a : Basis (Fin d) (𝓐 y) (grade f y), ∀ j, a j = A.column j y := by
  obtain ⟨c, hc⟩ := A.upper y hy
  obtain ⟨b, hb, hv⟩ := A.lower y hy
  obtain ⟨a, ha⟩ := quotient_basis (f y) c b (fun i ↦ by rw [hb, hc])
  exact ⟨a, fun j ↦ (ha j).trans (congrArg (f y).range.mkQ (hv j))⟩

theorem freeOn : (grade f).FreeOn A.U (Fin d) :=
  ModSh.freeOn_iff_basis.mpr ⟨A.column, A.column_reg, A.basis⟩

theorem freeAt (hx : x ∈ A.U) : (grade f).FreeAt x (Fin d) :=
  ⟨A.U, A.op.mem_nhds hx, A.freeOn⟩

/-- The prescribed lifts define a regular local right inverse, not just a
linear splitting on the fibre at the centre. -/
def splitting : LocalMatrix (grade f) E where
  U := A.U
  isOpen := A.op
  n := d
  v := A.column
  hv := A.column_reg
  basis := A.basis
  col := A.v
  reg := A.rv

theorem splitting_reg : (grade f).HomRegOn E A.U A.splitting.map := A.splitting.hol

theorem splitting_column (hx : x ∈ A.U) (j : Fin d) :
    A.splitting.map x (A.column j x) = A.v j x := A.splitting.map_v hx j

theorem right_inverse (hx : x ∈ A.U) :
    Function.RightInverse (A.splitting.map x) (f.range.mkQ x) := by
  obtain ⟨b, hb⟩ := A.basis x hx
  have he : (f.range.mkQ x).comp (A.splitting.map x) = LinearMap.id := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, hb, A.splitting_column hx]
    rfl
  exact fun z ↦ LinearMap.congr_fun he z

/-- Regularity of a raw quotient section is equivalent to regularity of its
canonical lift in this frame. -/
theorem regAt_iff (hx : x ∈ A.U) (s : (grade f).Raw) :
    (grade f).RegAt x s ↔ E.RegAt x (fun y ↦ A.splitting.map y (s y)) := by
  refine ⟨fun hs ↦ A.splitting_reg hx hs, fun hs ↦ (f.range.mkQ.regAt hs).congr ?_⟩
  filter_upwards [A.op.mem_nhds hx] with y hy using A.right_inverse hy (s y)

/-- In adapted coordinates the minor is literally one. This also provides
residue-test witnesses for downstream algebraization without importing it. -/
theorem exists_minor (hx : x ∈ A.U) :
    ∃ (c : Basis (Fin r) (𝓐 x) (F x)) (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x)),
      ((fibreEval x).mapMatrix (minor b (fun i ↦ f x (c i)))).det ≠ 0 := by
  obtain ⟨c, hc⟩ := A.upper x hx
  obtain ⟨b, hb, _⟩ := A.lower x hx
  have hm : minor b (fun i ↦ f x (c i)) = 1 := by
    ext i j
    change b.repr (f x (c j)) (.inl i) = _
    rw [hc, ← hb, Basis.repr_self]
    simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]
  exact ⟨c, b, by rw [hm, map_one, Matrix.det_one]; exact one_ne_zero⟩

end Frame

/-- The upper step need only be of finite type. Its relations vanish
locally because the image columns sit in a basis of the lower step. -/
theorem exists_of_spanning (f : F.Hom E) (hF : F.FTAt x) (hE : E.FPAt x)
    (c : Fin r → F x) (hc : Submodule.span (𝓐 x) (Set.range c) = ⊤)
    (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x))
    (h : ∀ i, b (.inl i) = f x (c i)) :
    ∃ A : Frame f r d, x ∈ A.U ∧ (∀ i, A.u i x = c i) ∧
      (∀ j, A.v j x = b (.inr j)) ∧ ∀ j, A.column j x = f.range.mkQ x (b (.inr j)) := by
  choose u hu eu using fun i ↦ F.exists_regAt (c i)
  choose v hv ev using fun j ↦ E.exists_regAt (b (.inr j))
  let w : Fin r ⊕ Fin d → E.Raw := Sum.elim (fun i ↦ f.rawMap (u i)) v
  have hw : ∀ k, E.RegAt x (w k) := by
    rintro (i|j)
    · exact f.regAt (hu i)
    · exact hv j
  have ew : ∀ k, b k = w k x := by
    rintro (i|j)
    · rw [h, ← eu]; rfl
    · exact (ev j).symm
  have hf := hF.eventually_span hu (by simp_rw [eu]; exact hc)
  have he := hE.eventually_basis hw b ew
  have hr := (eventually_all.mpr fun i ↦ (hu i).eventually).and
    (eventually_all.mpr fun j ↦ (hv j).eventually)
  obtain ⟨U, hU, ho, hx⟩ := mem_nhds_iff.mp (hr.and (hf.and he))
  let A : Frame f r d := {
    U := U, op := ho, u := u, v := v
    ru := fun i _ hy ↦ (hU hy).1.1 i
    rv := fun j _ hy ↦ (hU hy).1.2 j
    upper := by
      intro y hy
      obtain ⟨a, ha⟩ := (hU hy).2.2
      have li : LinearIndependent (𝓐 y) (fun i ↦ u i y) := by
        apply LinearIndependent.of_comp (f y)
        rw [show (f y) ∘ (fun i ↦ u i y) = a ∘ Sum.inl from
          funext fun i ↦ (ha (.inl i)).symm]
        exact a.linearIndependent.comp _ Sum.inl_injective
      exact ⟨Basis.mk li (hU hy).2.1.ge, fun i ↦ Basis.mk_apply _ _ i⟩
    lower := by
      intro y hy
      obtain ⟨a, ha⟩ := (hU hy).2.2
      exact ⟨a, fun i ↦ ha (.inl i), fun j ↦ ha (.inr j)⟩ }
  exact ⟨A, hx, eu, ev, fun j ↦ congrArg (f.range.mkQ x) (ev j)⟩

/-- Adapted bases are needed at one stalk only. Both the upper frame and
its image together with the given lifts remain bases on one common open. -/
theorem exists_of_adapted (f : F.Hom E) (hF : F.FTAt x) (hE : E.FPAt x)
    (c : Basis (Fin r) (𝓐 x) (F x)) (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x))
    (h : ∀ i, b (.inl i) = f x (c i)) :
    ∃ A : Frame f r d, x ∈ A.U ∧ (∀ i, A.u i x = c i) ∧
      (∀ j, A.v j x = b (.inr j)) ∧ ∀ j, A.column j x = f.range.mkQ x (b (.inr j)) :=
  exists_of_spanning f hF hE c c.span_eq b h

/-- Only the maximal minor on the *complex fibre* at the centre is tested. -/
theorem exists_of_minor (f : F.Hom E) (hF : F.FTAt x) (hE : E.FPAt x)
    (c : Basis (Fin r) (𝓐 x) (F x)) (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x))
    (hn : ((fibreEval x).mapMatrix (minor b (fun i ↦ f x (c i)))).det ≠ 0) :
    ∃ A : Frame f r d, x ∈ A.U ∧ (∀ i, A.u i x = c i) ∧
      (∀ j, A.v j x = b (.inr j)) ∧ ∀ j, A.column j x = f.range.mkQ x (b (.inr j)) := by
  rw [← RingHom.map_det] at hn
  obtain ⟨a, ha, he⟩ := adapted_of_minor b (fun i ↦ f x (c i))
    (isUnit_of_map_unit (fibreEval x) _ hn.isUnit)
  obtain ⟨A, hx, hu, hv, hq⟩ := exists_of_adapted f hF hE c a ha
  simp_rw [he] at hv hq
  exact ⟨A, hx, hu, hv, hq⟩

/-- Reindex the complementary family only: the prescribed columns stay in
place, with no permutation of the upper basis. -/
private theorem complete_fibre (v : Fin r → ((Fin r ⊕ Fin d) → ℂ))
    (hv : LinearIndependent ℂ v) :
    ∃ b : Basis (Fin r ⊕ Fin d) ℂ ((Fin r ⊕ Fin d) → ℂ), ∀ i, b (.inl i) = v i := by
  let b := Basis.sumExtend hv
  let _ := Module.Finite.finite_basis b
  let _ : Finite (Basis.sumExtendIndex hv) := Finite.of_injective
    (Sum.inr : ↥(Basis.sumExtendIndex hv) → Fin r ⊕ ↥(Basis.sumExtendIndex hv)) Sum.inr_injective
  let _ := Fintype.ofFinite (Basis.sumExtendIndex hv)
  have hc := Module.finrank_eq_card_basis b
  rw [Module.finrank_pi, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
  let e := Fintype.equivFinOfCardEq (Nat.add_left_cancel hc.symm)
  refine ⟨b.reindex (Equiv.sumCongr (Equiv.refl _) e), fun i ↦ ?_⟩
  rw [Basis.reindex_apply]
  change Basis.sumExtend hv (.inl i) = _
  simp only [Basis.sumExtend, Basis.reindex_apply, Basis.extend_apply_self]
  rfl

section Fibre
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Extend an independent family on the complex fibre and lift only its
complement by constant germs. The readout need not be a trivialization. -/
theorem adapted_of_fibre (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x)) (v : Fin r → E x)
    (a : E x →ₛₗ[fibreEval x] V) (hi : LinearIndependent ℂ (fun i ↦ a (v i))) :
    ∃ B : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x), ∀ i, B (.inl i) = v i := by
  let ι := Fin r ⊕ Fin d
  let ρ (z : E x) (k : ι) := fibreEval x (b.repr z k)
  let e := Pi.basisFun ℂ ι
  have hv : LinearIndependent ℂ (fun i ↦ ρ (v i)) := by
    apply LinearIndependent.of_comp (e.constr ℂ (fun k ↦ a (b k)))
    have ha (z : E x) : e.constr ℂ (fun k ↦ a (b k)) (ρ z) = a z := by
      rw [Basis.constr_apply_fintype, Basis.equivFun_apply]
      simp only [e, Pi.basisFun_repr, ρ, ← map_smulₛₗ, ← map_sum]
      exact congrArg a (b.sum_repr z)
    simpa only [Function.comp_def, ha] using hi
  obtain ⟨B, hB⟩ := complete_fibre _ hv
  let t (j : Fin d) (k : ι) : 𝓐 x := algebraMap ℂ (HolOs x) (B (.inr j) k)
  let w : ι → E x := Sum.elim v (fun j ↦ ∑ k, t j k • b k)
  have he : (fibreEval x).mapMatrix (b.toMatrix w) = e.toMatrix B := by
    ext k (i|j)
    · rw [Basis.toMatrix_apply, hB, Pi.basisFun_repr]
      rfl
    · rw [Basis.toMatrix_apply, Pi.basisFun_repr]
      change fibreEval x (b.repr (∑ l, t j l • b l) k) = _
      rw [b.repr_sum_self]
      exact (HolRing.value (A := HolOs x)).commutes _
  have hu : IsUnit (b.det w) := by
    apply isUnit_of_map_unit (fibreEval x)
    rw [Basis.det_apply, RingHom.map_det, he, ← Basis.det_apply]
    exact e.isUnit_det B
  obtain ⟨li, hs⟩ := b.is_basis_iff_det.mpr hu
  exact ⟨Basis.mk li hs.ge, fun i ↦ Basis.mk_apply _ _ _⟩

/-- No choice of pivot rows or even of an upper basis is required. -/
theorem exists_of_fibre (f : F.Hom E) (hF : F.FTAt x) (hE : E.FreeAt x (Fin (r+d)))
    (c : Fin r → F x) (hc : Submodule.span (𝓐 x) (Set.range c) = ⊤)
    (a : E x →ₛₗ[fibreEval x] V) (hi : LinearIndependent ℂ (fun i ↦ a (f x (c i)))) :
    ∃ A : Frame f r d, x ∈ A.U ∧ ∀ i, A.u i x = c i := by
  obtain ⟨b⟩ := hE.exists_basis
  obtain ⟨B, hb⟩ := adapted_of_fibre (b.reindex finSumFinEquiv.symm) (fun i ↦ f x (c i)) a hi
  obtain ⟨A, hx, hu, _⟩ := exists_of_spanning f hF hE.vbAt.fpAt c hc B hb
  exact ⟨A, hx, hu⟩

end Fibre

/-- The global conclusion concerns the actual cokernel sheaf. -/
theorem grade_vbOfRank_of_minor (f : F.Hom E) (hF : F.FT) (hE : E.FP)
    (h : ∀ x : Y.ratPt, ∃ (c : Basis (Fin r) (𝓐 x) (F x))
      (b : Basis (Fin r ⊕ Fin d) (𝓐 x) (E x)),
      ((fibreEval x).mapMatrix (minor b (fun i ↦ f x (c i)))).det ≠ 0) :
    (grade f).VBOfRank d := by
  intro x
  obtain ⟨c, b, hn⟩ := h x
  obtain ⟨A, hx, _⟩ := exists_of_minor f (hF x) (hE x) c b hn
  exact A.freeAt hx

section Filtration
variable {M : ModSh.{0,0,0} (HolSheaf Y.ratPt)} {P Q : M.Sub}

/-- Literal quotient of nested subsheaves, not of their fibres. -/
abbrev subquotient (h : P ≤ Q) := grade (ModSh.Sub.inclusion h)

abbrev project (h : P ≤ Q) : Q.mod.Hom (subquotient h) :=
  (ModSh.Sub.inclusion h).range.mkQ

theorem project_eq_iff (h : P ≤ Q) (u v : Q.mod x) :
    project h x u = project h x v ↔ u.val - v.val ∈ P x := by
  refine (Submodule.Quotient.eq ((ModSh.Sub.inclusion h x).range) (x := u) (y := v)).trans ?_
  constructor
  · rintro ⟨w, hw⟩
    change (u - v).val ∈ P x
    rw [← hw]
    exact w.property
  · exact fun hu ↦ ⟨⟨_, hu⟩, Subtype.ext rfl⟩

/-- The convention is decreasing: gr^p = F^p / F^(p+1). -/
abbrev adjacent (P : ℤ → M.Sub) (hP : Antitone P) (p : ℤ) :=
  subquotient (hP (show p ≤ p+1 by omega))

theorem adjacent_vbOfRank_of_minor (P : ℤ → M.Sub) (hP : Antitone P) (p : ℤ)
    (hu : (P (p+1)).mod.FT) (hl : (P p).mod.FP)
    (hn : ∀ x : Y.ratPt, ∃ (c : Basis (Fin r) (𝓐 x) ((P (p+1)).mod x))
      (b : Basis (Fin r ⊕ Fin d) (𝓐 x) ((P p).mod x)),
      ((fibreEval x).mapMatrix (minor b (fun i ↦
        ModSh.Sub.inclusion (hP (show p ≤ p+1 by omega)) x (c i)))).det ≠ 0) :
    (adjacent P hP p).VBOfRank d :=
  grade_vbOfRank_of_minor _ hu hl hn

/-- A full-rank readout in the ambient bundle suffices for the nested pair.
The ranks need not be presented as a sum and no order proof is required. -/
theorem exists_subquotient_of_fibre {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (h : P ≤ Q) (hP : P.mod.FTAt x) (hQ : Q.mod.FreeAt x (Fin n))
    (c : Basis (Fin r) (𝓐 x) (P.mod x)) (a : M x →ₛₗ[fibreEval x] V)
    (hi : LinearIndependent ℂ (fun i ↦ a (c i).val)) :
    ∃ A : Frame (ModSh.Sub.inclusion h) r (n-r), x ∈ A.U ∧ ∀ i, A.u i x = c i := by
  let _ := hQ.vbAt.ftAt.finite
  obtain ⟨b⟩ := hQ.exists_basis
  have hinj : Function.Injective (ModSh.Sub.inclusion h x) :=
    Submodule.inclusion_injective (ModSh.Sub.le_def.mp h x)
  have hr := (c.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hinj)).fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin, Fintype.card_fin] at hr
  exact exists_of_fibre (ModSh.Sub.inclusion h) hP
    (hQ.reindex (finCongr (show n = r + (n-r) by omega))) c c.span_eq
    (a.comp (Q.subtype x)) hi

end Filtration

section Incidence
open Positive.Active.Higgs.Plucker.GeneralSNC.Descent
variable {D : Set Y.X} {k n : ℕ} (S : System D k) (i : Y.ratPt)
  {P : Y.ratPt → Submodule ℂ (Cn k)} {L : Cn k →ₗ[ℂ] Cn r}
  {v : Fin r → Y.ratPt → Cn k}

/-- Take residues in the holomorphic coordinates of the actual lattice.
This is not evaluation of a possibly singular punctured representative. -/
def chartEval (x : Y.ratPt) : S.bundle x →ₛₗ[fibreEval x] Cn k where
  toFun u j := fibreEval x ((S.coords i x).symm u j)
  map_add' u w := by
    funext j
    simp only [map_add, Pi.add_apply]
  map_smul' t u := by
    funext j
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul]

theorem chartEval_lift {w : Y.ratPt → Cn k} (hw : HolAt w x) :
    chartEval S i x (S.liftVec i w x) = w x := by
  funext j
  change fibreEval x ((S.coords i x).symm (S.coords i x _) j) = _
  rw [LinearEquiv.symm_apply_apply]
  exact value_holGerm (regAt_pi.mp hw j)

/-- Coordinates of a regular section are represented near the centre by
one holomorphic vector, even when the centre is on the divisor. -/
theorem chartEval_holAt (hi : x ∈ (S.chart i).U) {s : S.bundle.Raw}
    (hs : S.bundle.RegAt x s) : HolAt (fun y ↦ chartEval S i y (s y)) x := by
  let u := (S.coords i x).symm (s x)
  have hu := hol_repVec u
  have he : s x = S.liftVec i (repVec u) x := by
    have hg : (fun j ↦ holGerm x (fun z ↦ repVec u z j)) = u :=
      funext fun j ↦ HolOs.holGerm_rep (u j)
    rw [System.liftVec, hg]
    exact ((S.coords i x).apply_symm_apply _).symm
  have hnear := hs.eventuallyEq (S.liftVec_reg i hi hu) he
  apply hu.congr
  filter_upwards [hnear, hu.eventually] with y hy hw
  rw [hy, chartEval_lift S i hw]

/-- Punctured normalization by constant rows persists at the crossing.
No independence of the extended columns at the centre is an input. -/
theorem independent_of_normal (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val) :
    LinearIndependent ℂ (fun b ↦ v b x) := by
  have := punctOn_neBot S.snc.isClosed S.snc.isCartier isOpen_univ (Set.mem_univ x)
  have := (punctOn_val D x Set.univ).neBot
  have he (b : Fin r) : L (v b x) = Pi.basisFun ℂ (Fin r) b := by
    have ht := (L.toContinuousLinearMap.continuous.continuousAt.tendsto.comp
      (hv b).continuousAt.tendsto).comp (punct_nhds D x)
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (hn.mono fun _ hz ↦ hz.1 b)
  apply LinearIndependent.of_comp L
  rw [show L ∘ (fun b ↦ v b x) = ⇑(Pi.basisFun ℂ (Fin r)) from funext he]
  exact (Pi.basisFun ℂ (Fin r)).linearIndependent

/-- A quotient of actual incidence extensions: a normal family is needed
only for the upper step. The lower step may come from any free subbundle. -/
theorem exists_of_normal {Q : S.bundle.Sub} (h : S.prolong P ≤ Q)
    (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val)
    (hQ : Q.mod.FreeAt x (Fin n)) :
    ∃ A : Frame (ModSh.Sub.inclusion h) r (n-r), x ∈ A.U ∧
      ∀ b, (A.u b x).val = S.liftVec i (v b) x := by
  obtain ⟨s, _, hs⟩ := S.bases_of_normal P i hi hv hn
  obtain ⟨he, c, hc⟩ := hs.self_of_nhds
  have he' (b : Fin r) : (c b).val = S.liftVec i (v b) x := by rw [hc, he]
  have hli : LinearIndependent ℂ (fun b ↦ chartEval S i x (c b).val) := by
    simp_rw [he', fun b ↦ chartEval_lift S i (hv b)]
    exact independent_of_normal S i hv hn
  obtain ⟨A, hx, hu⟩ := exists_subquotient_of_fibre h
    (S.freeAt_of_normal P i hi hv hn).vbAt.ftAt hQ c (chartEval S i x) hli
  exact ⟨A, hx, fun b ↦ by rw [hu, he']⟩

/-- If there is no jump on the punctured chart, the *whole* quotient
vanishes locally, even without any regularity of the two steps. -/
theorem freeAt_zero_of_punct {Q : Y.ratPt → Submodule ℂ (Cn k)}
    (h : S.prolong P ≤ S.prolong Q) (he : ∀ᶠ z in punct D x, Q z.val ≤ P z.val) :
    (subquotient h).FreeAt x (Fin 0) := by
  refine ModSh.freeAt_iff_basis.mpr ⟨Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
  filter_upwards [punct_near (Q := fun z ↦ Q z ≤ P z) he] with y hy
  have hle : S.prolong Q y ≤ S.prolong P y := by
    intro u hu
    obtain ⟨w, hw, _⟩ := S.represented u
    exact (S.mem_prolong P hw).mpr ((((S.mem_prolong Q hw).mp hu).and hy).mono
      fun _ hz ↦ hz.2 hz.1)
  have hs : Subsingleton (subquotient h y) := by
    constructor
    intro a b
    obtain ⟨u, rfl⟩ := (ModSh.Sub.inclusion h).range.mkQ_surjective y a
    obtain ⟨w, rfl⟩ := (ModSh.Sub.inclusion h).range.mkQ_surjective y b
    exact (project_eq_iff h u w).mpr (hle ((S.prolong Q y).sub_mem u.property w.property))
  exact ⟨Basis.empty _, fun j ↦ Fin.elim0 j⟩

end Incidence

section Readout
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- A semilinear readout of a stalk has the same complex span on any
basis. No complex vector space structure on the stalk is used. -/
theorem span_read_basis {ι : Type} [Fintype ι] (b : Basis ι (𝓐 x) (E x))
    (a : E x →ₛₗ[fibreEval x] V) :
    Submodule.span ℂ (Set.range (fun i ↦ a (b i))) = Submodule.span ℂ (Set.range a) := by
  apply le_antisymm (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨b i, rfl⟩))
  apply Submodule.span_le.mpr
  rintro _ ⟨w, rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
  refine ⟨fun i ↦ fibreEval x (b.repr w i), ?_⟩
  simp only [← map_smulₛₗ, ← map_sum]
  exact congrArg a (b.sum_repr w)

/-- Descend the fibre readout through the sheaf quotient. In particular
changing the representative by a section of the upper step is harmless. -/
def readGrade (f : F.Hom E) (a : E x →ₛₗ[fibreEval x] V) :
    grade f x →ₛₗ[fibreEval x] V ⧸ Submodule.span ℂ (Set.range (fun t ↦ a (f x t))) := by
  let W := Submodule.span ℂ (Set.range (fun t ↦ a (f x t)))
  refine (f x).range.liftQ (W.mkQ.comp a) ?_
  rintro _ ⟨t, rfl⟩
  exact (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span ⟨t, rfl⟩)

theorem readGrade_apply (f : F.Hom E) (a : E x →ₛₗ[fibreEval x] V) (w : E x) :
    readGrade f a (f.range.mkQ x w) =
      (Submodule.span ℂ (Set.range (fun t ↦ a (f x t)))).mkQ (a w) := rfl

/-- When the lower step has full fibre rank, the projected columns are
independent and span exactly the readout of the whole quotient. -/
theorem Frame.readGrade_basis {f : F.Hom E} (A : Frame f r d) (hx : x ∈ A.U)
    (a : E x →ₛₗ[fibreEval x] V) (ha : finrank ℂ (Submodule.span ℂ (Set.range a)) = r+d) :
    LinearIndependent ℂ (fun j ↦ readGrade f a (A.column j x)) ∧
    Submodule.span ℂ (Set.range (fun j ↦ readGrade f a (A.column j x))) =
      Submodule.span ℂ (Set.range (readGrade f a)) := by
  obtain ⟨b, hb, hv⟩ := A.lower x hx
  obtain ⟨c, hc⟩ := A.upper x hx
  obtain ⟨e, he⟩ := A.basis x hx
  refine ⟨?_, by simpa only [he] using span_read_basis e (readGrade f a)⟩
  have hi : LinearIndependent ℂ (fun i ↦ a (b i)) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, span_read_basis b a, ha,
      Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  have hW : Submodule.span ℂ (Set.range (fun i ↦ a (b (.inl i)))) =
      Submodule.span ℂ (Set.range (fun t ↦ a (f x t))) := by
    have ht := span_read_basis c (a.comp (f x))
    simp only [LinearMap.comp_apply, hc] at ht
    simp only [hb]
    exact ht
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  let W := Submodule.span ℂ (Set.range (fun t ↦ a (f x t)))
  have hz : W.mkQ (∑ l, g l • a (b (.inr l))) = 0 := by
    rw [map_sum]
    simp only [map_smul, hv]
    exact hg
  have hm := (Submodule.Quotient.mk_eq_zero W).mp hz
  rw [show W = _ from hW.symm] at hm
  obtain ⟨u, hu⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  apply Fintype.linearIndependent_iff.mp hi (Sum.elim (fun i ↦ -u i) g) _ (.inr j)
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib, hu, neg_add_cancel]

end Readout

section Residue
open Positive.Active.Higgs.Plucker.GeneralSNC.Descent
variable {D : Set Y.X} {k n : ℕ} (S : System D k) (i : Y.ratPt)
  (P Q : Y.ratPt → Submodule ℂ (Cn k))

/-- Read the genuine prolonged stalk in the ambient chart, including on the divisor. -/
def stepEval (x : Y.ratPt) : (S.prolong P).mod x →ₛₗ[fibreEval x] Cn k :=
  (chartEval S i x).comp ((S.prolong P).subtype x)

def stepImage (x : Y.ratPt) : Submodule ℂ (Cn k) :=
  Submodule.span ℂ (Set.range (stepEval S i P x))

variable {P Q} {L : Cn k →ₗ[ℂ] Cn r} {v : Fin r → Y.ratPt → Cn k}

/-- Holomorphic chart readout of a regular section of the prolonged step.
No normalized columns or rank conditions are needed. -/
theorem stepEval_holAt (hi : x ∈ (S.chart i).U)
    {s : (S.prolong P).mod.Raw} (hs : (S.prolong P).mod.RegAt x s) :
    HolAt (fun y ↦ stepEval S i P y (s y)) x :=
  chartEval_holAt S i hi ((S.prolong P).subtype.regAt hs)

theorem stepImage_mono (h : S.prolong P ≤ S.prolong Q) (x : Y.ratPt) :
    stepImage S i P x ≤ stepImage S i Q x := by
  apply Submodule.span_mono
  rintro _ ⟨w, rfl⟩
  exact ⟨ModSh.Sub.inclusion h x w, rfl⟩

/-- The normalized columns compute the residue subspace, not just its dimension. -/
theorem stepImage_of_normal (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val) :
    stepImage S i P x = Submodule.span ℂ (Set.range (fun b ↦ v b x)) ∧
      finrank ℂ (stepImage S i P x) = r := by
  obtain ⟨s, _, hs⟩ := S.bases_of_normal P i hi hv hn
  obtain ⟨he, c, hc⟩ := hs.self_of_nhds
  have he' (b : Fin r) : stepEval S i P x (c b) = v b x := by
    change chartEval S i x (c b).val = _
    rw [hc, he, chartEval_lift S i (hv b)]
  have eq : stepImage S i P x = Submodule.span ℂ (Set.range (fun b ↦ v b x)) := by
    rw [stepImage, ← span_read_basis c]
    simp only [he']
  refine ⟨eq, ?_⟩
  rw [eq, finrank_span_eq_card (independent_of_normal S i hv hn), Fintype.card_fin]

/-- On the complement the punctured normality test includes the point
itself. No condition on the assigned boundary values of `P` is used. -/
theorem stepImage_eq_comap_off (hi : x ∈ (S.chart i).U)
    (hx : x.val.support ∉ D) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val) :
    stepImage S i P x = (P x).comap ((S.chart i).basis x).toLinearMap := by
  rw [(stepImage_of_normal S i hi hv hn).1]
  simp only [punct, away, eventually_comap] at hn
  have h : S.Normal P i L v x := hn.self_of_nhdsWithin hx ⟨x, hx⟩ rfl
  exact Submodule.ext fun w ↦ (h.2 w).symm

/-- One neighbourhood of the crossing on which the identification holds
at every point off the divisor, in the original chart `i`. -/
theorem eventually_stepImage_eq_comap_of_normal (hi : x ∈ (S.chart i).U)
    (hv : ∀ b, HolAt (v b) x) (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val) :
    ∀ᶠ y in 𝓝 x, y.val.support ∉ D →
      stepImage S i P y = (P y).comap ((S.chart i).basis y).toLinearMap := by
  filter_upwards [(S.chart i).op.eventually_mem hi,
    eventually_all.mpr (fun b ↦ (hv b).eventually), punct_near (Q := S.Normal P i L v) hn]
      with y hy hv' hn' hx
  exact stepImage_eq_comap_off S i hy hx hv' hn'

/-- Quotient of the actual residue spaces in a common ambient chart. -/
def gradeEval (h : S.prolong P ≤ S.prolong Q) (x : Y.ratPt) :
    subquotient h x →ₛₗ[fibreEval x] Cn k ⧸ stepImage S i P x :=
  readGrade (ModSh.Sub.inclusion h) (stepEval S i Q x)

theorem gradeEval_project (h : S.prolong P ≤ S.prolong Q) (w : (S.prolong Q).mod x) :
    gradeEval S i h x (project h x w) =
      (stepImage S i P x).mkQ (stepEval S i Q x w) := rfl

theorem gradeEval_span (h : S.prolong P ≤ S.prolong Q) (x : Y.ratPt) :
    Submodule.span ℂ (Set.range (gradeEval S i h x)) =
      (stepImage S i Q x).map (stepImage S i P x).mkQ := by
  change _ = Submodule.map (stepImage S i P x).mkQ (Submodule.span ℂ (Set.range (stepEval S i Q x)))
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℂ)
  ext w
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := (ModSh.Sub.inclusion h).range.mkQ_surjective x u
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact ⟨project h x t, rfl⟩

/-- The same regular columns give bases in the chart residue quotients at
*every* point of a single open, including neighbouring boundary strata. -/
def Reads (h : S.prolong P ≤ S.prolong Q)
    (A : Frame (ModSh.Sub.inclusion h) r d) (y : Y.ratPt) : Prop :=
  LinearIndependent ℂ (fun j ↦ gradeEval S i h y (A.column j y)) ∧
    Submodule.span ℂ (Set.range (fun j ↦ gradeEval S i h y (A.column j y))) =
      (stepImage S i Q y).map (stepImage S i P y).mkQ

theorem reads_of_rank (h : S.prolong P ≤ S.prolong Q)
    (A : Frame (ModSh.Sub.inclusion h) r d) (hx : x ∈ A.U)
    (hr : finrank ℂ (stepImage S i Q x) = r+d) : Reads S i h A x := by
  obtain ⟨hli, hsp⟩ := A.readGrade_basis hx (stepEval S i Q x) hr
  exact ⟨hli, hsp.trans (gradeEval_span S i h x)⟩

/-- No minor needs to be chosen. The upper lifts are the prescribed
normalized columns throughout the open, not just at its centre. -/
theorem exists_of_normals (h : S.prolong P ≤ S.prolong Q)
    (hi : x ∈ (S.chart i).U) (hv : ∀ b, HolAt (v b) x)
    (hn : ∀ᶠ z in punct D x, S.Normal P i L v z.val)
    {R : Cn k →ₗ[ℂ] Cn n} {w : Fin n → Y.ratPt → Cn k}
    (hw : ∀ b, HolAt (w b) x) (hm : ∀ᶠ z in punct D x, S.Normal Q i R w z.val) :
    ∃ A : Frame (ModSh.Sub.inclusion h) r (n-r), x ∈ A.U ∧
      ∀ y ∈ A.U, (∀ b, (A.u b y).val = S.liftVec i (v b) y) ∧ Reads S i h A y := by
  obtain ⟨A, hx, hu⟩ := exists_of_normal S i h hi hv hn (S.freeAt_of_normal Q i hi hw hm)
  have hr := Submodule.finrank_mono (stepImage_mono S i h x)
  rw [(stepImage_of_normal S i hi hv hn).2, (stepImage_of_normal S i hi hw hm).2] at hr
  have he (b : Fin r) : ∀ᶠ y in 𝓝 x, (A.u b y).val = S.liftVec i (v b) y :=
    ((S.prolong P).subtype.regAt (A.ru b hx)).eventuallyEq (S.liftVec_reg i hi (hv b)) (hu b)
  have ht : ∀ᶠ y in 𝓝 x, y ∈ A.U ∧ (∀ b, (A.u b y).val = S.liftVec i (v b) y) ∧
      Reads S i h A y := by
    filter_upwards [A.op.mem_nhds hx, eventually_all.mpr he, (S.chart i).op.mem_nhds hi,
      eventually_all.mpr (fun b ↦ (hw b).eventually), punct_near (Q := S.Normal Q i R w) hm]
        with y hy he' hi' hw' hm'
    refine ⟨hy, he', reads_of_rank S i h A hy ?_⟩
    rw [(stepImage_of_normal S i hi' hw' hm').2, Nat.add_sub_of_le hr]
  obtain ⟨U, hU, ho, hx'⟩ := mem_nhds_iff.mp ht
  let B : Frame (ModSh.Sub.inclusion h) r (n-r) := {
    U := U, op := ho, u := A.u, v := A.v
    ru := fun b _ hy ↦ A.ru b (hU hy).1
    rv := fun j _ hy ↦ A.rv j (hU hy).1
    upper := fun y hy ↦ A.upper y (hU hy).1
    lower := fun y hy ↦ A.lower y (hU hy).1 }
  exact ⟨B, hx', fun _ hy ↦ (hU hy).2⟩

end Residue

#print axioms exists_of_normals
#print axioms gradeEval_span
#print axioms chartEval_holAt
#print axioms stepEval_holAt
#print axioms stepImage_eq_comap_off
#print axioms eventually_stepImage_eq_comap_of_normal
#print axioms stepImage_of_normal
#print axioms exists_of_minor
#print axioms adjacent_vbOfRank_of_minor
#print axioms exists_subquotient_of_fibre
#print axioms exists_of_normal
#print axioms freeAt_zero_of_punct
#print axioms Frame.basis
#print axioms Frame.regAt_iff
#print axioms Frame.right_inverse
#print axioms Frame.readGrade_basis
end Positive.Active.Deng.GradedFrame

/-! ## The effective filtration on the actual resolved sheet -/
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open scoped Classical TensorProduct
namespace Positive.Active
open PathGeneration HodgeAdapter TransverseOrders PolyDisc Deng
open Bridge434.Cech Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
open OrderComparison Resolved PathGeneration.LocalSystem TransportAdapter
open BoundaryDetection LogPullback
namespace SelectedFrame.Restriction
open Higgs.Plucker Q478.Twelve.PeriodFrames Q478.Twelve.CentralPolarization
open PureFrameTate Higgs.Plucker.Unipotent Higgs.Plucker.GeneralSNC
attribute [local instance] discreteGL discreteGL_spec FinitePatch.et FinitePatch.inc
  FinitePatch.sm SelectedFrame.Restriction.top
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J : ComplexAtlas R}
    {J₀ : ComplexAtlas R₀} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {M : Model V} {G H : Type} [Group G] [Countable G]
    [MulAction G (Flag M)] [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    [DistribMulAction G H] [SMulCommClass G ℝ H]
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {f : J.obj ⟶ J₀.obj} {P : FinitePatch J} {F : SelectedFrame G H L f P}
    (r : F.Restriction) {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] V} (h : PureFrameGrading.Compatible b G F.A F.q)
    {k : ℕ} (a : Cn k ≃ₗ[ℂ] (ℂ ⊗[ℝ] Commutant (J := J) G H F.A F.q F.i₀))
local notation "N₀" => Commutant (J := J) G H F.A F.q F.i₀
local notation "E₀" => (ℂ ⊗[ℝ] N₀)
open Higgs.Plucker.Transverse Descent

open Deng.GradedFrame

/-- There is no extra endpoint test for the successor of the last step. -/
private theorem properRank_mem_steps {k : ℕ} {N : Model (Cn k)} (B : Flag N) (p : ℤ)
    (hl : 0 < stepRank B p) (hh : stepRank B p < k) : p ∈ N.steps := by
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! h
    have he : B.fil p = ⊤ := top_unique (B.pos.top.symm.le.trans (B.pos.anti h.le))
    rw [stepRank, he, finrank_top] at hh
    simp [Cn] at hh
  · by_contra! h
    have he : B.fil p = ⊥ := bot_unique ((B.pos.anti (by omega : N.hi+1 ≤ p)).trans B.pos.bot.le)
    rw [stepRank, he, finrank_bot] at hl
    exact lt_irrefl _ hl

open LocalFrames
variable {Y U : SchFT ℂ} {j : P.O ⟶ Y} [IsOpenImmersion j.hom]
    {π : U ⟶ P.O} {d₀ : ℕ} (D : SheetModel π j (AtlasArc F.B F.C.covering F.C.laws j) d₀)

namespace GeneralChart
variable {r h a D} {x : D.Z.ratPt} (I : r.GeneralChart h a D x)

omit [IsOpenImmersion j.hom] in
theorem rankAtCenter_anti : Antitone I.m.rankAtCenter := by
  intro p q hpq
  exact Submodule.finrank_mono ((I.m.q _).pos.anti hpq)

omit [IsOpenImmersion j.hom] in
/-- One set of readouts per chart suffices for *all* integer indices. -/
theorem rankBound_all_of_subpole (hs : I.m.SubpoleReadouts (fun t ↦
    fullGauge I.m.commute I.m.character_unit (normalAxes I.n I.C.dim)
      (logBranch (normalAxes I.n I.C.dim) t))) (p : ℤ) : I.RankBound p := by
  apply I.rankBound_of_proper p
  intro hl hh
  exact I.rankBound_of_subpole p (properRank_mem_steps (I.m.q _) p hl hh) hs

end GeneralChart

local notation "k₀" => finrank ℂ E₀
local notation "Δ" => (Set.range D.w.hom)ᶜ
local notation "𝒜" => r.generalSystem h D
local notation "I₀" => r.generalChart h D

/-- This inclusion and quotient are defined before imposing any rank bounds. -/
theorem generalFlag_succ (p : ℤ) : r.generalFlag h D (p+1) ≤ r.generalFlag h D p :=
  r.generalFlag_antitone h D (by omega : p ≤ p+1)

abbrev generalGrade (p : ℤ) : ModSh.{0,0,0} (HolSheaf D.Z.ratPt) :=
  subquotient (r.generalFlag_succ h D p)

/-- Regular local lifts in the actual weight bundle, and bases of the actual
quotient both on stalks and in the chart residue spaces throughout the open. -/
theorem generalGrade_frame (p : ℤ) (x : D.Z.ratPt) (hu : (I₀ x).RankBound (p+1))
    (hl : (I₀ x).RankBound p) :
    ∃ A : GradedFrame.Frame (ModSh.Sub.inclusion (r.generalFlag_succ h D p))
        ((I₀ x).m.rankAtCenter (p+1)) ((I₀ x).m.rankAtCenter p - (I₀ x).m.rankAtCenter (p+1)),
      x ∈ A.U ∧ ∀ y ∈ A.U, Reads (𝒜) x (P := r.generalFibreStep h D (p+1))
        (Q := r.generalFibreStep h D p) (r.generalFlag_succ h D p) A y := by
  exact (r.generalFlag_normal h D (p+1) x hu).elim fun R hR ↦ hR.elim fun v hv ↦
    (r.generalFlag_normal h D p x hl).elim fun T hT ↦ hT.elim fun w hw ↦
    (exists_of_normals (𝒜) x (P := r.generalFibreStep h D (p+1)) (Q := r.generalFibreStep h D p)
      (L := R) (v := v) (R := T) (w := w) (r.generalFlag_succ h D p) ((𝒜).center x)
      hv.1 hv.2.2.2 hw.1 hw.2.2.2).elim fun A hA ↦ ⟨A, hA.1, fun y hy ↦ (hA.2 y hy).2⟩

/-- Equality of the two reference ranks forces the *sheaf* quotient to be
zero nearby. This argument never uses a limiting flag or a rank bound. -/
theorem generalGrade_freeAt_plateau (p : ℤ) (x : D.Z.ratPt)
    (he : (I₀ x).m.rankAtCenter p = (I₀ x).m.rankAtCenter (p+1)) :
    (r.generalGrade h D p).FreeAt x (Fin 0) := by
  apply freeAt_zero_of_punct (𝒜) (P := r.generalFibreStep h D (p+1))
    (Q := r.generalFibreStep h D p) (r.generalFlag_succ h D p)
  filter_upwards [punct_mem Δ ((I₀ x).C.open_patch.mem_nhds (I₀ x).C.mem_patch)] with z hz
  have ht := ((I₀ x).at_off hz z.property).1
  have eq : (I₀ x).m.gauged p ((I₀ x).t z.val) = (I₀ x).m.gauged (p+1) ((I₀ x).t z.val) :=
    (I₀ x).m.correctedStep_eq _ he ht
  intro w hw
  obtain ⟨u, rfl⟩ := ((I₀ x).patch.basis z.val).surjective w
  rw [r.generalFibreStep_iff h D x hz z.property, ← eq]
  exact (r.generalFibreStep_iff h D x hz z.property p u).mp hw

#print axioms GeneralChart.rankBound_all_of_subpole
#print axioms generalGrade_frame
#print axioms generalGrade_freeAt_plateau
end SelectedFrame.Restriction
end Positive.Active
end
