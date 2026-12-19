import DengSatCollars

/-! # Boundary Plücker tests for the saturated terminal image

The kernel and the saturated image are different sheaves. Take the torsion-free
exterior power of the former on the ambient sheet, dualize there, and only
then restrict. The comparison with the inverse determinant of the latter is
an actual morphism. Its surjectivity at a point is not deduced by restriction
of an effective divisor.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.Volume
open OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
namespace Positive.Active.Deng.SatSingular
open KernelSym TorsionDet Higgs.Plucker Kahler
set_option maxHeartbeats 3700000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

section Plucker
variable {X : Scheme.{0}} [IsIntegral X] {M E K : ModSh.{0,0,0} X.𝒪} {r : ℕ}
local notation "η" => genericPoint X
open private generic_comm from DengTorsionDet

/-- The torsion-free quotient is coherent in *arbitrary* generic rank.
Cut out the relations of a local finite cover by its generic kernel. -/
theorem torsionQuotient_fp [IsLocallyNoetherian X] (hM : M.FT) : (torsion M).quotient.FP := by
  intro x
  obtain ⟨ι,hι,hgen⟩ := hM x
  obtain ⟨p,hp,hs⟩ := ModSh.genAt_iff.mp hgen
  let S := fromGeneric (X.𝒪.free ι) (LinearMap.ker (p η))
  let q := (torsion M).mkQ
  let f := fun y ↦ (q y).comp (p y)
  have hf : (X.𝒪.free ι).HomRegAt (torsion M).quotient x f := (q.homRegAt x).comp hp
  have hfs : ∀ᶠ y in 𝓝 x, Surjective (f y) :=
    hs.mono fun y hy ↦ ((torsion M).mkQ_surjective y).comp hy
  have he : ∀ᶠ y in 𝓝 x, Exact (S.subtype y) (f y) := by
    filter_upwards [hp.eventually] with y hy v
    change (torsion M).mkQ y (p y v) = 0 ↔ _
    rw [quotient_zero_iff, generic_comm hy]
    exact ⟨fun hv ↦ ⟨⟨v,hv⟩,rfl⟩, by rintro ⟨w,rfl⟩; exact w.property⟩
  have hS : S.mod.FP := fromGeneric_fp (X.𝒪.vb_free ι).fp _
  exact ModSh.fpAt_iff_qc_ft.mpr ⟨.of_right_exact (S.subtype.homRegAt x) hf he hfs
    (hS.qc x) ((X.𝒪.vb_free ι).qc x), ((X.𝒪.vb_free ι).ft x).of_surjective hf hfs⟩

/-- Functoriality before dualization, without equal generic ranks. -/
def wedgePush (j : E.Hom K) (r : ℕ) : (wedgeImage E r).Hom (wedgeImage K r) :=
  (torsion _).liftQ (((torsion _).mkQ).comp (j.exterior r)) (by
    refine ModSh.Sub.le_def.mpr fun x v hv ↦ ?_
    change (genericGen x).actMod (E.exterior r) v = 0 at hv
    change (torsion (K.exterior r)).mkQ x (j.exterior r x v) = 0
    rw [quotient_zero_iff, generic_comm ((j.exterior r).homRegAt x), hv, map_zero])

variable (π : X ⟶ Sp ℂ) [Smooth π] (hE : E.FT) (hr : genericRank E = r) (hK : K.FP)

include π hK in
theorem wedgeKernel_fp (r : ℕ) : (wedgeImage K r).FP := by
  have := LocallyOfFiniteType.isLocallyNoetherian π
  exact torsionQuotient_fp (exterior_ft hK.ft r)

/-- Ambient sheaf of alternating kernel forms. There is no dualization of
an already restricted sheaf in this definition. -/
abbrev kernelForms (r : ℕ) := (wedgeKernel_fp π hK r).ihom X.𝒪.self

local notation "D₀" => detLine π hE hr

/-- Evaluate the determinant bidual on a restricted kernel form. -/
def pluckerArrow (j : E.Hom K) : (kernelForms π hK r).Hom (D₀⁻¹).toMod where
  stalk x := (detEquiv π hE hr x (show (D₀).toMod x from (1 : X.𝒪 x))).comp
    ((wedgePush j r x).lcomp (X.𝒪 x) (X.𝒪 x))
  good := by
    refine Sheets.map_of_regAt fun x s hs ↦ ?_
    obtain ⟨a,ha⟩ := (D₀).exists_frame' x
    apply LineBundle.toMod_regAt.mpr
    apply ha.inv.frame_iff.mpr
    rw [inv_inv]
    have hg := (detEquiv π hE hr).toHom.regAt (LineBundle.toMod_regAt.mpr ha)
    let t := fun y ↦ (s y).comp (wedgePush j r y)
    have ht : ((wedgeImage_fp π hE hr).ihom X.𝒪.self).RegAt x t :=
      (wedgeImage_fp π hE hr).regAt_ihom.mpr
        (((wedgeKernel_fp π hK r).regAt_ihom.mp hs).comp ((wedgePush j r).homRegAt x))
    have hu := (wedgeDual_fp π hE hr).regAt_ihom_iff.mp hg t ht
    change X.𝒪.RegAt x (fun y ↦ (show X.𝒪 y from a.val y) *
      (show X.𝒪 y from detEquiv π hE hr y (1 : X.𝒪 y) (t y)))
    convert hu using 1
    funext y
    have he := map_smul (detEquiv π hE hr y) (show X.𝒪 y from a.val y)
      (show (D₀).toMod y from (1 : X.𝒪 y))
    change detEquiv π hE hr y ((show X.𝒪 y from a.val y) * 1) = _ at he
    rw [mul_one] at he
    exact (DFunLike.congr_fun he (t y)).symm

/-- The evaluation formula holds even at non-free stalks. -/
theorem pluckerArrow_eval (j : E.Hom K) (x : X) (w : kernelForms π hK r x)
    (v : (E.exterior r) x) :
    (show X.𝒪 x from detMap π hE hr x v) * (show X.𝒪 x from pluckerArrow π hE hr hK j x w) =
      w ((torsion (K.exterior r)).mkQ x (j.exterior r x v)) := by
  have he := map_smul (detEquiv π hE hr x) (show X.𝒪 x from detMap π hE hr x v)
    (show (D₀).toMod x from (1 : X.𝒪 x))
  change detEquiv π hE hr x ((show X.𝒪 x from detMap π hE hr x v) * 1) = _ at he
  rw [mul_one] at he
  let u := w.comp (wedgePush j r x)
  exact (DFunLike.congr_fun he.symm u).trans (detMap_eval π hE hr x v u)

/-- A split inclusion suffices; the source need not be locally free, nor its
ordinary wedge locally equal to its determinant. The retraction is a germ. -/
theorem pluckerArrow_one_of_split (j : E.Hom K) (x : X) (p : K x →ₗ[X.𝒪 x] E x)
    (hp : p.comp (j x) = LinearMap.id) :
    ∃ w : kernelForms π hK r x, (show X.𝒪 x from pluckerArrow π hE hr hK j x w) = 1 := by
  obtain ⟨g,hg,eg⟩ := (hK.ihom E).exists_regAt p
  let u := (detMap π hE hr x).comp (Wedge.map r p)
  have hk : (torsion (K.exterior r)).stalk x ≤ LinearMap.ker u := by
    intro v hv
    change (genericGen x).actMod (K.exterior r) v = 0 at hv
    change detMap π hE hr x (Wedge.map r p v) = 0
    rw [detMap_zero_iff, ← eg, generic_comm ((hK.regAt_ihom.mp hg).exterior r), hv, map_zero]
  let w : kernelForms π hK r x := Submodule.liftQ _ u hk
  have hn : detMap π hE hr x ≠ 0 := fun hz ↦ detMap_generic_ne π hE hr
    ((genericGen x).mem_of_nhds ((exterior_ft hE r x).eventually_zero
      ((detMap π hE hr).homRegAt x) hz))
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp hn
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  refine ⟨w,mul_left_cancel₀ (show (show X.𝒪 x from detMap π hE hr x v) ≠ 0 from hv) ?_⟩
  rw [pluckerArrow_eval, mul_one]
  change detMap π hE hr x ((Wedge.map r p).comp (Wedge.map r (j x)) v) = detMap π hE hr x v
  rw [← Wedge.map_comp,hp,Wedge.map_id,LinearMap.id_apply]

omit [IsIntegral X] in
private theorem split_of_projective (P : K.Sub) (x : X) [Module.Projective (X.𝒪 x) (P.quotient x)] :
    ∃ p : K x →ₗ[X.𝒪 x] P.mod x, p.comp (P.subtype x) = LinearMap.id := by
  let q := P.mkQ x
  obtain ⟨g,hg⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr
    (P.mkQ_surjective x))
  let f := LinearMap.id - g.comp q
  have hf (v : K x) : f v ∈ P.stalk x := by
    apply (Submodule.Quotient.mk_eq_zero (P.stalk x)).mp
    change q (v - g (q v)) = 0
    rw [map_sub,show q (g (q v)) = q v from DFunLike.congr_fun hg _,sub_self]
  refine ⟨f.codRestrict (P.stalk x) hf,LinearMap.ext fun v ↦ P.subtype_injective x ?_⟩
  have hz : q (P.subtype x v) = 0 := (Submodule.Quotient.mk_eq_zero (P.stalk x)).mpr v.property
  change P.subtype x v - g (q (P.subtype x v)) = P.subtype x v
  rw [hz,map_zero,sub_zero]

/-- The quotient by saturation is torsion-free. Hence no splitting or
nonvanishing hypothesis at DVRs, even if the original image drops rank there. -/
theorem split_saturation_pid (i : M.Hom K) (x : X) [IsPrincipalIdealRing (X.Os x)]
    (hk : K.FT) : ∃ p : K x →ₗ[X.𝒪 x] (saturation i).mod x,
      p.comp ((saturation i).subtype x) = LinearMap.id := by
  let : IsPrincipalIdealRing (X.𝒪 x) := inferInstanceAs (IsPrincipalIdealRing (X.Os x))
  let : IsDomain (X.𝒪 x) := inferInstanceAs (IsDomain (X.Os x))
  let := (hk x).finite
  let := Module.Finite.of_surjective ((saturation i).mkQ x) ((saturation i).mkQ_surjective x)
  let := saturation_quotient_torsionFree i x
  let := Module.free_of_finite_type_torsion_free' (R := X.𝒪 x) (M := (saturation i).quotient x)
  exact split_of_projective _ x
end Plucker

section Slopes
variable {X : Scheme.{0}} {L T : X.Line}

/-- Pointwise nonvanishing at a single point suffices for effectivity. The cost
may increase, and there need not be a section at any prescribed exponent. -/
theorem approximable_of_sparse_eff [IsIntegral X] [CompactSpace X] [QuasiSeparatedSpace X]
    (h : ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧ QEff (T ^ p * L ^ q)) : Approximable L := by
  intro A hA s
  obtain ⟨k,_,he⟩ := hA.exists_eff_div T
  obtain ⟨p,q,hpq,ht⟩ := h (s*2*k)
  have h₁ := (he.qEff.pow p).mul ht
  rw [div_pow,← mul_assoc,div_mul_cancel,← pow_mul] at h₁
  have h₂ := (hA.qEff.pow (q - s*2*k*p)).mul (h₁.pow (s*2))
  rw [mul_pow,← mul_assoc,← pow_mul,show k*p*(s*2) = s*2*k*p by ring,← pow_add,
    Nat.sub_add_cancel hpq.le,pow_right_comm L q (s*2),← mul_pow,pow_mul L s 2] at h₂
  exact ⟨2,by decide,h₂.of_pow (Nat.zero_lt_of_lt hpq)⟩

variable {M : ModSh.{0,0,0} X.𝒪} {q : ℕ}

private def symmetricProduct (u : M.Hom L.toMod) (q : ℕ) :
    ModSh.Multi (fun _ : Fin q ↦ M) (L ^ q).toMod where
  stalk x := (MultilinearMap.mkPiRing (X.𝒪 x) (Fin q) (1 : X.𝒪 x)).compLinearMap
    (fun _ ↦ u x)
  good := by
    refine Sheets.map_of_regAt fun x v hv ↦ ?_
    have hp := LineBundle.regAt_prod (I := Finset.univ) (N := fun _ : Fin q ↦ L)
      (f := fun i ↦ (show X.Raw from fun y ↦ u y (v y i))) (fun i _ ↦
        LineBundle.toMod_regAt.mp (u.regAt (ModSh.regAt_pi_iff.mp hv i)))
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hp
    apply LineBundle.toMod_regAt.mpr
    convert hp using 1
    funext y
    change (∏ i, (show X.Os y from u y (v y i))) * 1 = _
    rw [mul_one,Finset.prod_apply]

private theorem symmetricEvaluation (u : M.Hom L.toMod) (q : ℕ) :
    ∃ g : (symSheaf M q).Hom (L ^ q).toMod, ∀ (x : X) (v : M x),
      (show X.𝒪 x from g x (quotient M q x (fun _ ↦ v))) = (show X.𝒪 x from u x v) ^ q := by
  let F := symmetricProduct u q
  have hp (x : X) (σ : Equiv.Perm (Fin q)) (v : Fin q → M x) : F x (v ∘ σ) = F x v :=
    congrArg (· * 1) (Equiv.prod_comp σ (fun i ↦ (show X.𝒪 x from u x (v i))))
  obtain ⟨g,hg,_⟩ := existsUnique_lift M q F hp
  refine ⟨g,fun x v ↦ ?_⟩
  have he := congrArg (fun f : ModSh.Multi (fun _ : Fin q ↦ M) (L ^ q).toMod ↦
    f x (fun _ ↦ v)) hg
  refine he.trans ?_
  change (∏ _ : Fin q, (show X.𝒪 x from u x v)) * 1 = _
  rw [mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

/-- Fibre span, not stalk generation: one may change the vector by any
multiple of the maximal ideal. All sections used in the span are global. -/
def InFiberSpan (M : ModSh.{0,0,0} X.𝒪) (x : X) (v : M x) : Prop :=
  letI : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  v ∈ Submodule.span (X.𝒪 x) (Set.range fun s : M.Sections ↦ s x ()) ⊔
    IsLocalRing.maximalIdeal (X.𝒪 x) • (⊤ : Submodule (X.𝒪 x) (M x))

theorem InFiberSpan.unit_section {x : X} {v : M x} (hv : InFiberSpan M x v)
    (u : M.Hom L.toMod) (hu : IsUnit (show X.𝒪 x from u x v)) :
    ∃ s : X.Raw, L.Reg s ∧ IsUnit (s x) := by
  let : IsLocalRing (X.𝒪 x) := inferInstanceAs (IsLocalRing (X.Os x))
  let l : M x →ₗ[X.𝒪 x] X.𝒪 x := u x
  let I := IsLocalRing.maximalIdeal (X.𝒪 x)
  by_contra! h
  apply (show ¬IsUnit (l v) from ?_) hu
  apply (IsLocalRing.mem_maximalIdeal _).mp
  change v ∈ Submodule.comap l I
  suffices hle : Submodule.span (X.𝒪 x) (Set.range fun s : M.Sections ↦ s x ()) ⊔
      I • (⊤ : Submodule (X.𝒪 x) (M x)) ≤ Submodule.comap l I from hle hv
  refine sup_le (Submodule.span_le.mpr ?_) (Submodule.smul_le.mpr ?_)
  · rintro _ ⟨a,rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mpr (h (fun y ↦ u y (a y ()))
      (fun y ↦ LineBundle.toMod_regAt.mp (u.regAt (Sheets.global_iff_regAt.mp a.isGlobal y))))
  · intro c hc m _
    rw [Submodule.mem_comap,map_smul,smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hc

/-- Test only the projective direction singled out by a nonzero minor.
It suffices to span its image in the double dual; in particular we never
assume that sections of a reflexive power lift to the ordinary power. -/
def PureAt (M : ModSh.{0,0,0} X.𝒪) (x : X) (v : M x) (T : X.Line) (q : ℕ) : Prop :=
  InFiberSpan ((symSheaf M q).twist T) x (quotient M q x (fun _ ↦ v)) ∨
  ∃ h : (symSheaf M q).FP, ∃ hd : (h.ihom X.𝒪.self).FP,
    InFiberSpan ((hull h hd).twist T) x (intoHull h hd x (quotient M q x (fun _ ↦ v)))

theorem PureAt.unit_section {x : X} {v : M x} (h : PureAt M x v T q)
    (u : M.Hom L.toMod) (hu : IsUnit (show X.𝒪 x from u x v)) :
    ∃ s : X.Raw, (T * L ^ q).Reg s ∧ IsUnit (s x) := by
  obtain ⟨g,hg⟩ := symmetricEvaluation u q
  have he : IsUnit (show X.𝒪 x from g x (quotient M q x (fun _ ↦ v))) := by
    rw [hg]; exact hu.pow q
  rcases h with h | ⟨hp,hd,h⟩
  · exact h.unit_section (L := T * L ^ q) (g.twist T) he
  · exact h.unit_section (L := T * L ^ q) ((evalLine hp hd g).twist T) he
end Slopes

section Branch
open private integral_stratum from DengSatCollars
variable {X Y : Scheme.{0}} {L : X.Line} {M : ModSh.{0,0,0} X.𝒪}

/-- The vanishing locus of the actual map of sheaves, not the rank drop
locus of the original unsaturated image. -/
def baseLocus (u : M.Hom L.toMod) : Set X :=
  {x | ∀ v : M x, ¬IsUnit (show X.𝒪 x from u x v)}

theorem baseLocus_closed (u : M.Hom L.toMod) : IsClosed (baseLocus u) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨v,hv⟩ := not_forall_not.mp (show ¬∀ v : M x, ¬IsUnit
    (show X.𝒪 x from u x v) from hx)
  obtain ⟨s,hs,rfl⟩ := M.exists_regAt v
  have ht := LineBundle.toMod_regAt.mp (u.regAt hs)
  exact Filter.mem_of_superset ((X.unitOpen _).isOpen.mem_nhds (ht.mem_unitOpen.mpr hv))
    (fun y hy h ↦ h (s y) (Scheme.isUnit_of_mem_unitOpen hy))

/-- The coefficient sheaf is pulled back *before* taking powers. Thus the
sections on a branch need not lift anywhere, even generically. -/
def BranchDirection (u : M.Hom L.toMod) (i : Y ⟶ X) (y : Y) : Prop :=
  ∃ T : Y.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧ ∃ v : M (i y),
    IsUnit (show X.𝒪 (i y) from u (i y) v) ∧
      PureAt (i.map𝒪.pullMod M) y (i.map𝒪.unitMod M y v) (T ^ p) q

/-- Sufficient variant involving only the coefficient sheaf. The budget and
exponents may also depend on the direction, and only the fibre is tested. -/
def BranchPowers (M : ModSh.{0,0,0} X.𝒪) (i : Y ⟶ X) (y : Y) : Prop :=
  ∀ v : M (i y), ∃ T : Y.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
    PureAt (i.map𝒪.pullMod M) y (i.map𝒪.unitMod M y v) (T ^ p) q

theorem BranchPowers.direction {i : Y ⟶ X} {y : Y} {u : M.Hom L.toMod}
    (h : BranchPowers M i y) (hn : i y ∉ baseLocus u) : BranchDirection u i y := by
  obtain ⟨v,hv⟩ := not_forall_not.mp (show ¬∀ v : M (i y), ¬IsUnit
    (show X.𝒪 (i y) from u (i y) v) from hn)
  obtain ⟨T,hT⟩ := h v
  refine ⟨T,fun b ↦ ?_⟩
  obtain ⟨p,q,hpq,hg⟩ := hT b
  exact ⟨p,q,hpq,v,hv,hg⟩

/-- Nonvanishing of sparse sections with sublinear cost at a single point.
The auxiliary line may depend on the point. -/
def SparseAt (L : Y.Line) (y : Y) : Prop :=
  ∃ T : Y.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
    ∃ s : Y.Raw, (T ^ p * L ^ q).Reg s ∧ IsUnit (s y)

theorem BranchDirection.units {i : Y ⟶ X} {y : Y} {u : M.Hom L.toMod}
    (h : BranchDirection u i y) : SparseAt (i.lineMap L) y := by
  obtain ⟨T,hT⟩ := h
  refine ⟨T,fun b ↦ ?_⟩
  obtain ⟨p,q,hpq,v,hv,hg⟩ := hT b
  let f := (i.map𝒪.mapLine L).precomp u
  refine ⟨p,q,hpq,hg.unit_section f.fromPull ?_⟩
  rw [ModSh.Map.fromPull_unitMod]
  exact hv.map (i.mapOs y)

/-- A single point of the stratum suffices, even when the branch is singular
or nonreduced. Only a section nonzero at that point is restricted. -/
theorem SparseAt.approximable {Z : Scheme.{0}} [IsIntegral Z] [CompactSpace Z]
    [QuasiSeparatedSpace Z] {L : Y.Line} {y : Y}
    (h : SparseAt L y) (g : Z ⟶ Y) (hy : y ∈ Set.range g) :
    Approximable (g.lineMap L) := by
  obtain ⟨z,rfl⟩ := hy
  obtain ⟨T,hT⟩ := h
  apply approximable_of_sparse_eff (T := g.lineMap T)
  intro b
  obtain ⟨p,q,hpq,s,hs,hu⟩ := hT b
  have he : Eff (g.lineMap (T ^ p * L ^ q)) :=
    ⟨g.rawMap s,hs.pull g,z,hu.map (g.mapOs z)⟩
  rw [map_mul,map_pow,map_pow] at he
  exact ⟨p,q,hpq,he.qEff⟩

theorem BranchDirection.approximable {Z : Scheme.{0}} [IsIntegral Z] [CompactSpace Z]
    [QuasiSeparatedSpace Z] {i : Y ⟶ X} {y : Y} {u : M.Hom L.toMod}
    (h : BranchDirection u i y) (g : Z ⟶ Y) (hy : y ∈ Set.range g) :
    Approximable ((g ≫ i).lineMap L) := by
  rw [Scheme.Hom.comp_lineMap]
  exact h.units.approximable g hy

variable {Z : SchFT ℂ} {A : Z.X.Line} {F : ModSh.{0,0,0} Z.X.𝒪}
  {u : F.Hom A.toMod} {S : Set Z.X}

/-- The reduced stratum need not itself be a boundary component. The choice
of a containing component is made at its generic point. -/
theorem SparseAt.on_stratum (hc : IsClosed S) (hi : IsIrreducible S)
    {J : Z.X.IdealSheafData} {y : J.subscheme} (hy : J.subschemeι y = hi.genericPoint)
    (h : SparseAt (J.subschemeι.lineMap A) y) : Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := integral_stratum hi
  let a := (boundaryIdeal S).subschemeι
  have := QuasiCompact.compactSpace_of_compactSpace a
  have := LocallyOfFiniteType.isLocallyNoetherian a
  have hg := hi.isGenericPoint_genericPoint hc
  have hsub : J.subschemeι.ker ≤ a.ker := by
    rw [J.ker_subschemeι,show a.ker = boundaryIdeal S from (boundaryIdeal S).ker_subschemeι]
    apply Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp
    change closure S ⊆ (J.support : Set Z.X)
    rw [hc.closure_eq]
    have hm : hi.genericPoint ∈ (J.support : Set Z.X) := by
      rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨y,hy⟩
    exact fun _ hz ↦ (hg.specializes hz).mem_closed J.support.isClosed hm
  let g := IsClosedImmersion.lift J.subschemeι a hsub
  have eg : g ≫ J.subschemeι = a := IsClosedImmersion.lift_fac _ _ _
  have hm : hi.genericPoint ∈ Set.range a := by
    dsimp [a]; rw [Scheme.IdealSheafData.range_subschemeι,coe_support_boundaryIdeal,hc.closure_eq]
    exact hg.mem
  obtain ⟨z,hz⟩ := hm
  suffices y ∈ Set.range g by
    rw [show (boundaryIdeal S).subschemeι = g ≫ J.subschemeι from eg.symm,Scheme.Hom.comp_lineMap]
    exact h.approximable g this
  refine ⟨z,J.subschemeι.isClosedEmbedding.injective ?_⟩
  change (g ≫ J.subschemeι) z = _
  rw [eg,hz,hy]

theorem BranchDirection.on_stratum (hc : IsClosed S) (hi : IsIrreducible S)
    {J : Z.X.IdealSheafData} {y : J.subscheme} (hy : J.subschemeι y = hi.genericPoint)
    (h : BranchDirection u J.subschemeι y) : Approximable ((boundaryIdeal S).subschemeι.lineMap A) :=
  h.units.on_stratum hc hi hy

/-- A test on just one reduced closed subscheme, including when it is singular
or reducible. Closed points, gluing choices and simultaneous exponents are absent. -/
def SparseOn (B : Set X) (L : X.Line) : Prop :=
  ∀ y : (boundaryIdeal B).subscheme, (closure {(boundaryIdeal B).subschemeι y}).Infinite →
    SparseAt ((boundaryIdeal B).subschemeι.lineMap L) y

theorem sparseOn_of_generated {T : X.Line} (h : ∀ m : ℕ, (T * L ^ m).GloballyGenerated)
    (B : Set X) : SparseOn B L := by
  let i := (boundaryIdeal B).subschemeι
  intro y _
  refine ⟨i.lineMap T,fun b ↦ ⟨1,b+1,by simp,?_⟩⟩
  rw [pow_one]
  have hg := (h (b+1)).pull i
  rw [map_mul,map_pow] at hg
  exact hg y

theorem SparseOn.stratum {B : Set Z.X} (h : SparseOn B A)
    (hc : IsClosed S) (hi : IsIrreducible S) (hs : S ⊆ B) (hf : S.Infinite) :
    Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  have hg := hi.isGenericPoint_genericPoint hc
  have hm : hi.genericPoint ∈ Set.range (boundaryIdeal B).subschemeι := by
    rw [Scheme.IdealSheafData.range_subschemeι,coe_support_boundaryIdeal]
    exact subset_closure (hs hg.mem)
  obtain ⟨y,hy⟩ := hm
  exact (h y (by rw [hy,hg.def]; exact hf)).on_stratum hc hi hy
end Branch

section Exceptional
variable {X : Scheme.{0}} [IsIntegral X] {M K : ModSh.{0,0,0} X.𝒪} {r : ℕ}
    (π : X ⟶ Sp ℂ) [Smooth π] (i : M.Hom K) (hK : K.FP) (hS : (saturation i).mod.FT)
    (hr : genericRank (saturation i).mod = r)
local notation "η" => genericPoint X
local notation "U₁" => pluckerArrow π hS hr hK (ModSh.Sub.subtype (saturation i))

/-- The support of the Plücker cokernel misses every split point. -/
theorem outside_of_split (x : X) (p : K x →ₗ[X.𝒪 x] (saturation i).mod x)
    (hp : p.comp ((saturation i).subtype x) = LinearMap.id) : x ∉ baseLocus U₁ := by
  obtain ⟨v,hv⟩ := pluckerArrow_one_of_split π hS hr hK _ x p hp
  exact fun h ↦ h v (by rw [hv]; exact isUnit_one)

/-- No exceptional point in codimension one on the smooth sheet. -/
theorem outside_of_coheight (x : X) (hx : Order.coheight x ≤ 1) : x ∉ baseLocus U₁ := by
  have := π.isRegularLocalRing x
  have : IsPrincipalIdealRing (X.Os x) := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 6 1).mp
    rw [Scheme.coheight_of_regular] at hx
    have h : IsLocalRing.embeddingDim (X.Os x) ≤ 1 := by exact_mod_cast hx
    exact h
  obtain ⟨p,hp⟩ := split_saturation_pid i x hK.ft
  exact outside_of_split π i hK hS hr x p hp

/-- Equal generic ranks give a splitting everywhere, independent of the
original image's degeneration, since we work with its saturation. -/
theorem outside_of_full_rank (he : genericRank K = r) (x : X) : x ∉ baseLocus U₁ := by
  let : Field (X.𝒪 η) := inferInstanceAs (Field X.Fn)
  let := (hK.ft η).finite
  let := (hS η).finite
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank (X.𝒪 η) ((saturation i).mod η) = finrank (X.𝒪 η) (K η) from hr.trans he.symm)
    ).mp ((saturation i).subtype_injective η)
  have ht (w : K x) : w ∈ (saturation i).stalk x := by
    obtain ⟨z,hz⟩ := hs ((genericGen x).actMod K w)
    obtain ⟨v,rfl⟩ := toSaturation_generic_surjective i z
    exact ⟨v,hz⟩
  exact outside_of_split π i hK hS hr x (LinearMap.id.codRestrict _ ht) rfl

/-- Data of the specific minor, keeping the source, target and rank visible
without unfolding their large sheaf presentations. -/
structure MinorMap (K F : ModSh.{0,0,0} X.𝒪) (r : ℕ) (L : X.Line) where
  hom : F.Hom (L⁻¹).toMod
  codim : ∀ x ∈ baseLocus hom, 1 < Order.coheight x
  full : genericRank K = r → baseLocus hom = ∅

/-- The actual minor satisfies both bounds by splitting the saturation.
The equalities here just permit naming the sheaf and determinant. -/
def saturationMinor (S : K.Sub) (hs : S = saturation i) (hS' : S.mod.FT)
    (hr' : genericRank S.mod = r) (F : ModSh.{0,0,0} X.𝒪) (L : X.Line)
    (hf : F = kernelForms π hK r) (hl : L = detLine π hS' hr') : MinorMap K F r L := by
  subst S F L
  refine ⟨pluckerArrow π hS' hr' hK (saturation i).subtype, ?_, ?_⟩
  · exact fun x hx ↦ lt_of_not_ge fun h ↦ outside_of_coheight π i hK hS' hr' x h hx
  · exact fun h ↦ Set.eq_empty_iff_forall_notMem.mpr (outside_of_full_rank π i hK hS' hr' h)

omit [IsIntegral X] in
/-- A non-closed point has coheight at most one on a surface. -/
theorem coheight_surface (dim : topologicalKrullDim X ≤ 2) {x : X}
    (hx : (closure {x}).Infinite) : Order.coheight x ≤ 1 := by
  have hn : ¬closure {x} ⊆ {x} := fun h ↦ hx ((Set.finite_singleton x).subset h)
  obtain ⟨y,hy,hyx⟩ := Set.not_subset.mp hn
  have hy' : x ⤳ y := specializes_iff_mem_closure.mpr hy
  have hlt : y < x := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hy')
    (fun h ↦ hyx ((Scheme.le_iff_specializes.mp h).antisymm hy').eq)
  have hd : Order.coheight y ≤ 2 := WithBot.coe_le_coe.mp
    ((Scheme.coheight_le_dim y).trans (by simpa using dim))
  exact (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((Order.coheight_add_one_le hlt).trans hd)
end Exceptional

section Threefold
open TopologicalSpace
variable {Z : SchFT ℂ} {B : Set Z.X}

/-- On a threefold an infinite irreducible closed subset of a codimension
at least two closed locus is a whole component. This is a finite set of
*subvarieties*, not a finiteness assertion about the set of their points. -/
theorem finite_residual (dim : topologicalKrullDim Z.X ≤ 3) (hc : IsClosed B)
    (hcod : ∀ x ∈ B, 1 < Order.coheight x) :
    {S : Set Z.X | IsClosed S ∧ IsIrreducible S ∧ S ⊆ B ∧ S.Infinite}.Finite := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  obtain ⟨𝒞,hf,hc',hi',he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  refine hf.subset ?_
  rintro S ⟨hS,hi,hs,hinf⟩
  have hg := hi.isGenericPoint_genericPoint hS
  obtain ⟨C,hC,hm⟩ := Set.mem_sUnion.mp (show hi.genericPoint ∈ ⋃₀ 𝒞 by rw [← he]; exact hs hg.mem)
  have hgen := (hi' C hC).isGenericPoint_genericPoint (hc' C hC)
  have hsp := hgen.specializes hm
  by_cases heq : hi.genericPoint = (hi' C hC).genericPoint
  · rw [← hg.def,heq,hgen.def]; exact hC
  exfalso
  have hlt := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp)
    (fun h ↦ heq ((Scheme.le_iff_specializes.mp h).antisymm hsp).eq)
  have hcod' := hcod _ (show (hi' C hC).genericPoint ∈ B by
    rw [he]; exact Set.mem_sUnion.mpr ⟨C,hC,hgen.mem⟩)
  obtain ⟨y,hy,hyn⟩ := Set.not_subset.mp (show ¬ S ⊆ {hi.genericPoint} from
    fun h ↦ hinf ((Set.finite_singleton _).subset h))
  have hsp' := hg.specializes hy
  have hlt' := lt_of_le_not_ge (Scheme.le_iff_specializes.mpr hsp')
    (fun h ↦ hyn ((Scheme.le_iff_specializes.mp h).antisymm hsp').eq)
  have hd : Order.coheight y ≤ 3 := WithBot.coe_le_coe.mp
    ((Scheme.coheight_le_dim y).trans (by simpa using dim))
  have h₂ : Order.coheight hi.genericPoint ≤ 2 :=
    (ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp ((Order.coheight_add_one_le hlt').trans hd)
  exact hcod'.not_ge ((ENat.add_le_add_iff_right (by simp : (1 : ℕ∞) ≠ ⊤)).mp
    ((Order.coheight_add_one_le hlt).trans h₂))

open private integral_stratum from DengSatCollars

/-- These tests are on each reduced curve individually. In particular the
individual twists do not have to extend to the ambient scheme. -/
theorem sparse_curve_test {A : Z.X.Line} {S : Set Z.X} (hi : IsIrreducible S)
    (h : ∃ T : (boundaryIdeal S).subscheme.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
      QEff (T ^ p * (boundaryIdeal S).subschemeι.lineMap A ^ q)) :
    Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  have := QuasiCompact.compactSpace_of_compactSpace Z.π
  have := LocallyOfFiniteType.isLocallyNoetherian Z.π
  have := integral_stratum hi
  have := QuasiCompact.compactSpace_of_compactSpace (boundaryIdeal S).subschemeι
  have := LocallyOfFiniteType.isLocallyNoetherian (boundaryIdeal S).subschemeι
  obtain ⟨T,hT⟩ := h
  exact approximable_of_sparse_eff hT

/-- If the residual locus is of codimension at least two in dimension at
most three, a *finite* list of intrinsic sparse effectiveness tests is both
necessary and sufficient. The list depends only on the locus, not on `A`. -/
theorem finite_curve_criterion (dim : topologicalKrullDim Z.X ≤ 3) (hc : IsClosed B)
    (hcod : ∀ x ∈ B, 1 < Order.coheight x) :
    ∃ 𝒞 : Set (Set Z.X), 𝒞.Finite ∧ (∀ S, S ∈ 𝒞 ↔ IsClosed S ∧ IsIrreducible S ∧
      S ⊆ B ∧ S.Infinite) ∧ ∀ A : Z.X.Line,
      ((∀ S : Set Z.X, IsClosed S → IsIrreducible S → S ⊆ B → S.Infinite →
        Approximable ((boundaryIdeal S).subschemeι.lineMap A)) →
        ∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated) →
      ((∃ T : Z.X.Line, ∀ n : ℕ, (T * A ^ n).GloballyGenerated) ↔
        ∀ S ∈ 𝒞, ∃ T : (boundaryIdeal S).subscheme.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
          QEff (T ^ p * (boundaryIdeal S).subschemeι.lineMap A ^ q)) := by
  refine ⟨_,finite_residual dim hc hcod,fun _ ↦ Iff.rfl,fun A h ↦ ⟨?_,?_⟩⟩
  · rintro ⟨T,hT⟩ S ⟨_,hi,_,_⟩
    have := integral_stratum hi
    let i := (boundaryIdeal S).subschemeι
    refine ⟨i.lineMap T, fun b ↦ ⟨1,b+1,by simp,?_⟩⟩
    rw [pow_one]
    have hg := (hT (b+1)).pull i
    rw [map_mul,map_pow] at hg
    exact hg.eff.qEff
  · exact fun ht ↦ h fun S hS hi hs hf ↦ sparse_curve_test hi (ht S ⟨hS,hi,hs,hf⟩)
end Threefold

section Reduction
open private surface_eq from DengSatCollars
variable {Z : SchFT ℂ} {A : Z.X.Line} {D : Set Z.X} {F : ModSh.{0,0,0} Z.X.𝒪}
  {u : F.Hom A.toMod} {ι : Type} {I : ι → Z.X.IdealSheafData}

/-- At a positive-dimensional generic point choose just one incident label.
No compatibility at crossings and no common twist is required. -/
def Directions (I : ι → Z.X.IdealSheafData) (D : Set Z.X) (u : F.Hom A.toMod) : Prop :=
  ∀ x ∈ D, (closure {x}).Infinite → x ∉ baseLocus u →
    ∃ (j : ι) (y : (I j).subscheme), (I j).subschemeι y = x ∧
      BranchDirection u (I j).subschemeι y

theorem directions_of_powers (h : ∀ x ∈ D, (closure {x}).Infinite → x ∉ baseLocus u →
    ∃ (j : ι) (y : (I j).subscheme), (I j).subschemeι y = x ∧
      BranchPowers F (I j).subschemeι y) : Directions I D u := by
  intro x hx hinf hn
  obtain ⟨j,y,hy,hp⟩ := h x hx hinf hn
  exact ⟨j,y,hy,hp.direction (hy.symm ▸ hn)⟩

theorem Directions.off_base (hp : Directions I D u)
    {S : Set Z.X} (hc : IsClosed S) (hi : IsIrreducible S) (hs : S ⊆ D) (hf : S.Infinite)
    (hne : ¬ S ⊆ baseLocus u) : Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  have hg := hi.isGenericPoint_genericPoint hc
  have hn : hi.genericPoint ∉ baseLocus u := fun h ↦ hne (fun _ hy ↦
    (hg.specializes hy).mem_closed (baseLocus_closed u) h)
  obtain ⟨j,y,hy,h⟩ := hp _ (hs hg.mem) (hg.def.symm ▸ hf) hn
  exact h.on_stratum hc hi hy

/-- Where the comparison does not vanish the test is on kernel forms only.
The leftover line tests live entirely in the closed exceptional set. -/
theorem Directions.strata (hp : Directions I D u)
    (hb : ∀ S : Set Z.X, IsClosed S → IsIrreducible S → S ⊆ D ∩ baseLocus u → S.Infinite →
      Approximable ((boundaryIdeal S).subschemeι.lineMap A))
    (S : Set Z.X) (hc : IsClosed S) (hi : IsIrreducible S) (hs : S ⊆ D) (hf : S.Infinite) :
    Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  by_cases hx : S ⊆ baseLocus u
  · exact hb S hc hi (Set.subset_inter hs hx) hf
  exact hp.off_base hc hi hs hf hx

/-- A finite exceptional set, even if nonempty, needs no line tests. -/
theorem Directions.strata_of_small (hp : Directions I D u)
    (hb : ∀ x ∈ D, (closure {x}).Infinite → x ∉ baseLocus u) :
    ∀ S : Set Z.X, IsClosed S → IsIrreducible S → S ⊆ D → S.Infinite →
      Approximable ((boundaryIdeal S).subschemeι.lineMap A) := by
  apply hp.strata
  intro S hc hi hs hf
  have hg := hi.isGenericPoint_genericPoint hc
  exact (hb _ (hs hg.mem).1 (hg.def.symm ▸ hf) (hs hg.mem).2).elim

/-- Ordinary generic generation or generic generation of the double dual
on the reduced branch suffices; this input is independent of the minor map. -/
def GenericPowers {Y : Scheme.{0}} [IsIntegral Y] (N : ModSh.{0,0,0} Y.𝒪) : Prop :=
  ∃ T : Y.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
    (GeneratedAtGeneric ((symSheaf N q).twist (T ^ p)) ∨
      ∃ h : (symSheaf N q).FP, ∃ hd : (h.ihom Y.𝒪.self).FP,
        GeneratedAtGeneric ((hull h hd).twist (T ^ p)))

theorem GenericPowers.branch {Y : Scheme.{0}} [IsIntegral Y] {i : Y ⟶ Z.X}
    (hg : GenericPowers (i.map𝒪.pullMod F)) : BranchPowers F i (genericPoint Y) := by
  obtain ⟨T,hT⟩ := hg
  intro v
  refine ⟨T,fun b ↦ ?_⟩
  obtain ⟨p,q,hpq,h⟩ := hT b
  refine ⟨p,q,hpq,?_⟩
  rcases h with h | ⟨h,hd,hg⟩
  · left
    unfold InFiberSpan
    rw [show Submodule.span _ _ = ⊤ from h,top_sup_eq]
    exact Submodule.mem_top
  · refine .inr ⟨h,hd,?_⟩
    unfold InFiberSpan
    rw [show Submodule.span _ _ = ⊤ from hg,top_sup_eq]
    exact Submodule.mem_top

/-- Only finitely many generic tests are needed on an SNC surface. No tests
on the singular locus of the kernel sheaf appear in this statement. -/
theorem directions_of_surface (dim : topologicalKrullDim Z.X ≤ 2) [IsIntegral Z.X]
    (hs : Z.π.SNC I) (hi : ∀ j, IsIrreducible ((I j).support : Set Z.X))
    (hd : ∀ x, x ∈ D ↔ ∃ j, x ∈ (I j).support)
    (hp : ∀ j, ((I j).support : Set Z.X).Infinite →
      ∀ [IsIntegral (I j).subscheme], GenericPowers ((I j).subschemeι.map𝒪.pullMod F)) :
    Directions I D u := by
  apply directions_of_powers
  intro x hx hinf _
  obtain ⟨j,hj⟩ := (hd x).mp hx
  have hd' : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D := ⟨_,I,hs,hd⟩
  obtain ⟨z,hz⟩ := hd'.dense_compl.nonempty
  have hsub : closure {x} ⊆ (I j).support :=
    closure_minimal (Set.singleton_subset_iff.mpr hj) (I j).support.isClosed
  have he := surface_eq dim isClosed_closure isIrreducible_singleton.closure (I j).support.isClosed
    (hi j) hsub ⟨z,fun h ↦ hz ((hd z).mpr ⟨j,h⟩)⟩ hinf
  have : IsIntegral (I j).subscheme := by
    rw [isIntegral_iff_irreducibleSpace_and_isReduced]
    refine ⟨?_,hs.reduced_label j⟩
    rw [(I j).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.irreducibleSpace_iff,
      ← isIrreducible_iff_irreducibleSpace,Scheme.IdealSheafData.range_subschemeι]
    exact hi j
  refine ⟨j,genericPoint _,?_,(hp j (hinf.mono hsub)).branch⟩
  have hgen := (genericPoint_spec (I j).subscheme).image (I j).subschemeι.continuous
  rw [Set.image_univ,Scheme.IdealSheafData.range_subschemeι,(I j).support.isClosed.closure_eq] at hgen
  exact hgen.eq he
end Reduction

#print axioms torsionQuotient_fp
#print axioms wedgePush
#print axioms wedgeKernel_fp
#print axioms kernelForms
#print axioms pluckerArrow
#print axioms pluckerArrow_eval
#print axioms pluckerArrow_one_of_split
#print axioms split_saturation_pid
#print axioms approximable_of_sparse_eff
#print axioms InFiberSpan
#print axioms InFiberSpan.unit_section
#print axioms PureAt
#print axioms PureAt.unit_section
#print axioms baseLocus
#print axioms baseLocus_closed
#print axioms BranchDirection
#print axioms BranchPowers
#print axioms BranchPowers.direction
#print axioms SparseAt
#print axioms SparseAt.approximable
#print axioms SparseAt.on_stratum
#print axioms SparseOn
#print axioms sparseOn_of_generated
#print axioms SparseOn.stratum
#print axioms BranchDirection.units
#print axioms BranchDirection.approximable
#print axioms BranchDirection.on_stratum
#print axioms outside_of_split
#print axioms outside_of_coheight
#print axioms outside_of_full_rank
#print axioms saturationMinor
#print axioms coheight_surface
#print axioms finite_residual
#print axioms sparse_curve_test
#print axioms finite_curve_criterion
#print axioms Directions
#print axioms directions_of_powers
#print axioms Directions.off_base
#print axioms Directions.strata
#print axioms Directions.strata_of_small
#print axioms GenericPowers
#print axioms GenericPowers.branch
#print axioms directions_of_surface

end Positive.Active.Deng.SatSingular

/-! ## Actual terminal kernel, saturation in that kernel, and the uncorrected image -/
open CategoryTheory.Limits Bridge434.Cech Bridge434.Jac OAI.NumberTheory.EffectiveVojta
open Positive Positive.Active Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames
namespace Positive.Active.SelectedFrame.SectionModel.MarkedGrading
open Deng Higgs PathGeneration.LocalSystem OrderComparison Restriction Deng.TorsionDet
  Deng.MetricCocycle Deng.SatSingular
open scoped TensorProduct
attribute [local instance] discreteGL discreteGL_spec SheetModel.integral SheetModel.smooth SheetModel.proj
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
variable {S S₀ : Scheme.{0}} {R : Atlas S} {R₀ : Atlas S₀} {J₀ : ComplexAtlas R₀}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {I : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag I)]
  [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
  [SMulCommClass G ℝ H] {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag I) x}
  {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
  {F : SelectedFrame G H L f P} {l : ℕ} {X : F.SectionModel (l+1)}
  {b : (ℂ ⊗[ℝ] H) ≃ₗ[ℂ] E} {h : PureFrameGrading.Compatible b G F.A F.q} {n : ℕ}
  (A : X.MarkedGrading h n) (hu : UpperPower h X.W n X.D)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {M : Model V}
local notation "hQ" => vb_of_split A.vb A.e
local notation "C₁" => gradingOfBlocks A.Q hQ A.θ
local notation "hL" => le_of_eq (And.left (gradingOfBlocks_spec A.Q hQ A.θ))
local notation "hB" => gradingOfBlocks_last_vb A.Q hQ A.θ
local notation "i₁" => A.initial hu
local notation "hi₁" => A.nonzero hu
local notation "D₁" => X.T.lastSatDet C₁ i₁ hi₁ hL hB
local notation "R₁" => X.T.lastRank C₁ i₁ hi₁ hL hB
local notation "k₁" => Chain.lastOrder (Chain.ofGrading C₁) i₁ hi₁
local notation "θ₁" => Chain.θ (Chain.ofGrading C₁) k₁
local notation "j₁" => X.T.lastInclusion C₁ i₁ hi₁ hL hB
local notation "S₁" => TorsionDet.saturation (ModSh.Hom.comp (ModSh.Sub.subtype (ModSh.Hom.ker θ₁)) j₁)
local notation "Δ₁" => X.T.B.μ.hom ⁻¹' X.W.edge
local notation "J₁" => X.T.B.boundary.J
local notation "L₁" => X.T.lastDet C₁ i₁ hi₁ hL hB
local notation "hK₁" => X.T.B.grading_kernel_fp C₁ (ModSh.VB.fp hB) k₁
local notation "hS₁" => ModSh.FP.ft (X.T.lastSaturation_fp C₁ i₁ hi₁ hL hB)
local notation "hr₁" => X.T.lastSaturation_rank C₁ i₁ hi₁ hL hB

/-- Alternating forms on the actual final Higgs kernel. The wedge degree is
that of the contraction image, not the generic rank of the entire kernel. -/
def lastKernelForms : ModSh.{0,0,0} X.T.B.Z.X.𝒪 :=
  kernelForms (K := (θ₁).ker.mod) X.T.B.Z.π hK₁ R₁

/-- Use the saturation in the kernel here. The saturation in the Hodge piece
(`S₁`) is used only for the interior metric and never substituted for it. -/
def lastMinor :=
  @saturationMinor X.T.B.Z.X _ (X.T.lastImage C₁ i₁ hi₁ hL hB) (θ₁).ker.mod R₁
    X.T.B.Z.π _ j₁ hK₁ (X.T.lastSaturation C₁ i₁ hi₁ hL hB)
    (Twisted.lastSaturation.eq_def X.T C₁ i₁ hi₁ hL hB) hS₁ hr₁ (A.lastKernelForms hu) D₁
    (lastKernelForms.eq_def A hu) (Twisted.lastSatDet.eq_def X.T C₁ i₁ hi₁ hL hB)

/-- The comparison to the actual inverse saturated determinant. -/
def lastPlucker := (A.lastMinor hu).hom

local notation "U₁" => A.lastPlucker hu
local notation "B₁" => baseLocus U₁
local notation "P₁" => Directions (Z := X.T.B.Z) (A := D₁⁻¹) (F := A.lastKernelForms hu) J₁ Δ₁ U₁

theorem lastPlucker_closed : IsClosed B₁ := baseLocus_closed U₁

theorem lastPlucker_codim (x : X.T.B.Z.X) (hx : x ∈ B₁) : 1 < Order.coheight x :=
  (A.lastMinor hu).codim x hx

theorem lastPlucker_full (hr : genericRank (θ₁).ker.mod = R₁) : B₁ = ∅ :=
  (A.lastMinor hu).full hr

/-- Everywhere away from the exceptional locus, this is a result on the
actual boundary line, with no Gram, collar or determinant-positivity input. -/
theorem lastSat_boundary (hp : P₁) (K : Set X.T.B.Z.X)
    (hc : IsClosed K) (hi : IsIrreducible K) (hs : K ⊆ Δ₁) (hf : K.Infinite)
    (hne : ¬ K ⊆ B₁) : Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹) :=
  hp.off_base hc hi hs hf hne

/-- A single twist on the whole compactification, for *all* exponents.
The only residual line tests are inside the codimension ≥ 2 base locus. -/
theorem gram_generated_of_directions {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁)
    (hb : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ ∩ B₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) :
    ∃ T : X.T.B.Z.X.Line, ∀ m : ℕ, (T * D₁⁻¹ ^ m).GloballyGenerated := by
  have hd := X.T.B.full_snc.isClosed
  have hk := X.T.lastSaturation_le_ker C₁ i₁ hi₁ hL hB
  exact generated_of_strata (Z := X.T.B.Z) (A := D₁⁻¹) (D := Δ₁) hd X.T.B.full_snc.isCartier
    (fun y hy ↦ (hi.gramAt hd y hy).good hk) (hi.slow hd (hi.entries he)) (hp.strata hb)

theorem gram_collars_of_directions {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁)
    (hb : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ ∩ B₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) : ∃ T, FixedCollars Δ₁ D₁⁻¹ T := by
  obtain ⟨T,hT⟩ := A.gram_generated_of_directions hu C hi he hp hb
  exact ⟨T,fixedCollars_of_generated hT Δ₁⟩

/-- The *same* twist, restricted, works simultaneously on every label. -/
theorem gram_branches_of_directions {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁)
    (hb : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ ∩ B₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) : ∃ T : X.T.B.Z.X.Line, ∀ j, ∀ m : ℕ,
    ((J₁ j).subschemeι.lineMap T * (J₁ j).subschemeι.lineMap D₁⁻¹ ^ m).GloballyGenerated := by
  obtain ⟨T,hT⟩ := A.gram_generated_of_directions hu C hi he hp hb
  refine ⟨T,fun j m ↦ ?_⟩
  simpa only [map_mul,map_pow] using (hT m).pull (J₁ j).subschemeι

/-- Keep the effective correction in the right direction. We do not claim
that the unsaturated inverse determinant is nef on the boundary. -/
theorem gram_lastDet_of_directions {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁)
    (hb : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ ∩ B₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) : Approximable L₁⁻¹ := by
  obtain ⟨_,hw⟩ := A.gram_collars_of_directions hu C hi he hp hb
  simpa only [div_eq_mul_inv,← mul_assoc,inv_mul_cancel,one_mul] using
    (A.sat_of_gram_cover hu C hi he hw).mul_eff (X.T.lastSatDet_div_lastDet C₁ i₁ hi₁ hL hB)

theorem block_of_gram_directions {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁)
    (hb : ∀ K : Set X.T.B.Z.X, IsClosed K → IsIrreducible K → K ⊆ Δ₁ ∩ B₁ → K.Infinite →
      Approximable ((boundaryIdeal K).subschemeι.lineMap D₁⁻¹)) : X.BlockDet :=
  ⟨A.V,A.Q,A.vb,A.e,A.θ,i₁,hi₁,A.gram_lastDet_of_directions hu C hi he hp hb⟩

theorem block_of_gram_small_base {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁) (hf : (Δ₁ ∩ B₁).Finite) : X.BlockDet :=
  A.block_of_gram_directions hu C hi he hp fun _ _ _ hs hinf ↦ (hinf (hf.subset hs)).elim

theorem block_of_gram_full_rank {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁) (hr : genericRank (θ₁).ker.mod = R₁) : X.BlockDet := by
  apply A.block_of_gram_small_base hu C hi he hp
  rw [A.lastPlucker_full hu hr,Set.inter_empty]
  exact Set.finite_empty

/-- In arbitrary dimension one can work entirely on the single reduced
exceptional locus, with no smoothness hypothesis on it. The twist can depend
on the point and the cost on the desired slope. The forward implication uses
no comparison between ambient and intrinsic symmetric powers. -/
theorem gram_generated_iff_sparse {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁) : (∃ T : X.T.B.Z.X.Line, ∀ m : ℕ, (T * D₁⁻¹ ^ m).GloballyGenerated) ↔
      SparseOn (Δ₁ ∩ B₁) D₁⁻¹ := by
  constructor
  · rintro ⟨T,hT⟩
    exact sparseOn_of_generated hT _
  · intro hs
    exact A.gram_generated_of_directions hu C hi he hp fun _ hc hir hsub hf ↦
      hs.stratum hc hir hsub hf

theorem block_of_gram_sparse {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁) (hs : SparseOn (Δ₁ ∩ B₁) D₁⁻¹) : X.BlockDet := by
  obtain ⟨_,hT⟩ := (A.gram_generated_iff_sparse hu C hi he hp).mpr hs
  exact A.block_of_gram_cover hu C hi he (fixedCollars_of_generated hT Δ₁)

/-- On a threefold only a finite set of exceptional curves remains after the
kernel direction tests. Each curve can use its own auxiliary line, its own
exponents, and rational effectivity instead of global generation. -/
theorem gram_generated_iff_finite_curves {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (hp : P₁) (dim : topologicalKrullDim X.T.B.Z.X ≤ 3) :
    ∃ 𝒞 : Set (Set X.T.B.Z.X), 𝒞.Finite ∧ (∀ K, K ∈ 𝒞 ↔ IsClosed K ∧ IsIrreducible K ∧
      K ⊆ Δ₁ ∩ B₁ ∧ K.Infinite) ∧
      ((∃ T : X.T.B.Z.X.Line, ∀ m : ℕ, (T * D₁⁻¹ ^ m).GloballyGenerated) ↔
        ∀ K ∈ 𝒞, ∃ T : (boundaryIdeal K).subscheme.Line, ∀ b : ℕ, ∃ p q : ℕ, b*p < q ∧
          QEff (T ^ p * (boundaryIdeal K).subschemeι.lineMap D₁⁻¹ ^ q)) := by
  obtain ⟨𝒞,hf,hmem,ht⟩ := finite_curve_criterion (Z := X.T.B.Z) dim
    (X.T.B.full_snc.isClosed.inter (A.lastPlucker_closed hu))
    (fun x hx ↦ A.lastPlucker_codim hu x hx.2)
  exact ⟨𝒞,hf,hmem,ht D₁⁻¹ (A.gram_generated_of_directions hu C hi he hp)⟩

/-- On a surface even the exceptional tests disappear. Only generic generation
of sparse ordinary or bidual powers on the infinite boundary curves remains. -/
theorem block_of_gram_surface_kernel {ι : Type} (C : GramCover Δ₁ D₁⁻¹ R₁ ι)
    (hi : C.Interior M θ₁ S₁ (fun y : X.T.B.Z.ratPt ↦ y.val)) (he : C.Diagonals)
    (dim : topologicalKrullDim X.T.B.Z.X ≤ 2)
    (hg : ∀ j, ((J₁ j).support : Set X.T.B.Z.X).Infinite → ∀ [IsIntegral (J₁ j).subscheme],
      GenericPowers ((J₁ j).subschemeι.map𝒪.pullMod (A.lastKernelForms hu))) : X.BlockDet := by
  have hsnc : X.T.B.Z.π.SNC J₁ := X.T.B.μ.over ▸ X.T.B.boundary.hs
  have hdir : P₁ := directions_of_surface (Z := X.T.B.Z) (A := D₁⁻¹) (D := Δ₁)
    (F := A.lastKernelForms hu) (u := U₁) dim hsnc X.T.B.boundary.irred X.T.B.boundary.support hg
  apply A.block_of_gram_strata hu C hi he
  apply hdir.strata_of_small
  exact fun x _ hx h ↦ (A.lastPlucker_codim hu x h).not_ge (coheight_surface dim hx)

#print axioms lastKernelForms
#print axioms lastMinor
#print axioms lastPlucker
#print axioms lastPlucker_closed
#print axioms lastPlucker_codim
#print axioms lastPlucker_full
#print axioms lastSat_boundary
#print axioms gram_generated_of_directions
#print axioms gram_collars_of_directions
#print axioms gram_branches_of_directions
#print axioms gram_lastDet_of_directions
#print axioms block_of_gram_directions
#print axioms block_of_gram_small_base
#print axioms block_of_gram_full_rank
#print axioms gram_generated_iff_sparse
#print axioms block_of_gram_sparse
#print axioms gram_generated_iff_finite_curves
#print axioms block_of_gram_surface_kernel

end Positive.Active.SelectedFrame.SectionModel.MarkedGrading
end
