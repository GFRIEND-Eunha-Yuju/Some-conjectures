import ModelHiggs
import RelativeStep

/-! # The fibre test using the degree operator of §4.1

A single endomorphism germ through the Hodge grading operator detects the
period differential. Its first jet can be compared with the algebraic Higgs
contraction at an ordinary complex point of a model.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Bridge434.Cech NumberField Module Filter Topology
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Q478.Cover Q478.Cover.BoundaryInertia Q478.Hodge Q478.Hodge.HodgeGrading
set_option maxHeartbeats 5000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration PathGeneration.LocalSystem TransportAdapter
open TransverseOrders BoundaryDetection HodgeAdapter
namespace Higgs
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {M : Model V} {n : ℕ} {F : Cn n → Flag M} {z u : Cn n}

/-- On the p-th filtration quotient the grading acts by the scalar p. -/
theorem degree_mod_next (B : Flag M) (p : ℤ) (v : V) (hv : v ∈ B.fil p) :
    (grading B).degree v - (p : ℂ) • v ∈ B.fil (p+1) := by
  let f := (grading B).degree - (p : ℂ) • LinearMap.id (R := ℂ) (M := V)
  suffices h : (grading B).step p ≤ (B.fil (p+1)).comap f by
    rw [grading_step] at h
    exact h hv
  refine iSup₂_le fun i hi x hx => ?_
  change (grading B).degree x - (p : ℂ) • x ∈ B.fil (p+1)
  rw [(grading B).homogeneous i x hx]
  rcases hi.eq_or_lt with he | hl
  · rw [he,sub_self]; exact zero_mem _
  · have ht := B.pos.anti (show p+1 ≤ i by omega) hx.1
    exact sub_mem (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ ht)

/-- A section of the endomorphism filtration through the degree operator.
Only the value at the centre is required to respect the splitting. -/
structure DegreeLift (F : Cn n → Flag M) (z : Cn n) (T : Cn n → V →L[ℂ] V) : Prop where
  hol : AnalyticAt ℂ T z
  value : ∀ v, T z v = (grading (F z)).degree v
  preserves : ∀ᶠ y in 𝓝 z, ∀ p v, v ∈ (F y).fil p → T y v ∈ (F y).fil p

/-- The derivative of a single lift of the grading detects every visible
period direction. Compare `T s - p s` with a lift from the next step. -/
theorem DegreeLift.invisible_of_derivative {T : Cn n → V →L[ℂ] V} (hT : DegreeLift F z T)
    (h : Horizontal (fun y => (F y).fil) z)
    (hd : ∀ p v, v ∈ (F z).fil p → fderiv ℂ T z u v ∈ (F z).fil p) :
    u ∈ invisible (fun y => (F y).fil) z := by
  intro p s hs
  let t := fun y => T y (s y) - (p : ℂ) • s y
  have ht : IsSection (fun y => (F y).fil) z p t := by
    have ht' : AnalyticAt ℂ (fun y => T y (s y)) z :=
      ((ContinuousLinearMap.id ℂ (V →L[ℂ] V)).analyticAt_bilinear _).comp (hT.hol.prod hs.hol)
    refine ⟨ht'.sub (analyticAt_const.smul hs.hol), ?_⟩
    filter_upwards [hs.mem,hT.preserves] with y hy hp
    exact sub_mem (hp p _ hy) (Submodule.smul_mem _ _ hy)
  have htz : t z ∈ (F z).fil (p+1) := by
    dsimp only [t]; rw [hT.value]
    exact degree_mod_next _ _ _ hs.mem.self_of_nhds
  obtain ⟨r,hr,he,hrd⟩ := h.lift _ _ htz
  have hr' : IsSection (fun y => (F y).fil) z p r :=
    ⟨hr.hol,hr.mem.mono fun y hy => (F y).pos.anti (by omega) hy⟩
  have hu : fderiv ℂ r z u ∈ (F z).fil p := by simpa using hrd u
  have hdt := h.fderiv_graph_of_section (F z).mem_hood ht u (t z) rfl
  rw [h.fderiv_graph_of_section (F z).mem_hood hr' u _ (by rw [he]),
    Flag.graph_eq (F z).mem_hood hu, sub_self, eq_comm, sub_eq_zero] at hdt
  have hm : fderiv ℂ t z u ∈ (F z).fil p := hdt.symm ▸ (F z).graph_mem _ _ _
  let w := fderiv ℂ s z u
  have hw : w ∈ (F z).fil (p-1) := all_sections h u p s hs.hol hs.mem
  have ha := degree_mod_next (F z) (p-1) w hw
  rw [sub_add_cancel, Int.cast_sub, Int.cast_one, sub_smul, one_smul] at ha
  have de := ((hT.hol.differentiableAt.hasFDerivAt.clm_apply hs.hol.differentiableAt.hasFDerivAt).sub
    (hs.hol.differentiableAt.hasFDerivAt.const_smul (p : ℂ))).fderiv
  change fderiv ℂ ((fun y => T y (s y)) - (p : ℂ) • s) z u ∈ (F z).fil p at hm
  rw [de] at hm
  change T z w + fderiv ℂ T z u (s z) - (p : ℂ) • w ∈ (F z).fil p at hm
  rw [hT.value] at hm
  have hx := sub_mem ha (sub_mem hm (hd p _ hs.mem.self_of_nhds))
  convert hx using 1
  dsimp only [w]
  abel

/-- A lift inside the actual centralizer exists by horizontality. No analytic
variation of the orthogonal splitting is needed. -/
theorem exists_degreeLift (h : Horizontal (fun y => (F y).fil) z)
    {U : Set (Cn n)} (hu : U ∈ 𝓝 z) :
    ∃ T, DegreeLift F z T ∧ ∀ y, (T y).toLinearMap ∈ commutant (fixing M (fun w => (F w).fil) U) := by
  let f := fun w => (F w).fil
  let H := fixing M f U
  let D := normedCommutant H
  let e : ↥D ≃ₗ[ℂ] commutant H := toCommutant H
  have hh := (transfer_at (C := ↥D) e (Set.Subset.refl H) hu
    (Eventually.of_forall fun y => (F y).pos) h).1
  have hp : (grading (F z)).degree ∈ commutant H := by
    apply (grading (F z)).degree_mem
    rintro _ ⟨g,rfl,hg,_,hf⟩
    exact preserves_grade (F z) g hg (hf z (mem_of_mem_nhds hu))
  obtain ⟨w,hw⟩ := e.surjective ⟨_,hp⟩
  have hw' : w ∈ centralFil e (F z).fil 0 := by
    intro p v hv
    change (e w).val v ∈ (F z).fil (p+0)
    rw [hw,add_zero]
    have hv' := (F z).pos.anti (show p ≤ p+1 by omega) (degree_mod_next (F z) p v hv)
    simpa only [sub_add_cancel] using add_mem hv' (Submodule.smul_mem _ (p : ℂ) hv)
  obtain ⟨s,hs,hsz,_⟩ := hh.lift 0 w hw'
  let B : ↥D →L[ℂ] V →L[ℂ] V := LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((commutant H).subtype.comp e.toLinearMap))
  refine ⟨B ∘ s,⟨(B.analyticAt _).comp hs.hol,?_,?_⟩, fun y => (e (s y)).property⟩
  · intro v
    change (e (s z)).val v = _
    rw [hsz,hw]
  · filter_upwards [hs.mem] with y hy
    intro p v hv
    have h' := hy p v hv
    change (e (s y)).val v ∈ (F y).fil (p+0) at h'
    rw [add_zero] at h'
    exact h'

section Coefficients
variable {Z : Scheme.{0}} {N E : ModSh.{0,0,0} Z.𝒪} {x : Z.pt ℂ}

/-- Read a cotangent vector in a chosen frame by evaluation at a complex point. -/
def readForm (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support))
    (m : N x.support) (u : Cn n) : ℂ := ∑ j, x.evalOs (b.repr m j) * u j

private theorem readForm_dual (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support))
    (m : N x.support) : letI := x.evalOs.toAlgebra
    ∀ δ : N x.support →ₗ[Z.Os x.support] ℂ, readForm (N := N) x b m (fun j => δ (b j)) = δ m := by
  let := x.evalOs.toAlgebra
  intro δ
  conv => rhs; rw [← b.sum_repr m, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul δ _ _).symm

/-- Local comparison for one column of the central Higgs field. For each
coordinate direction, the images of the algebraic forms give the derivative
of the lifted degree operator modulo filtration-preserving terms. Neither
frame of the source nor independence of the coefficient operators is needed. -/
def DegreeFormula (F : Cn n → Flag M) (z : Cn n) (x : Z.pt ℂ) (ω : E.Hom N)
    (b : Basis (Fin n) (Z.Os x.support) (N x.support)) {k : ℕ}
    (a : Fin k → E x.support) (R : Fin k → V →ₗ[ℂ] V) (T : Cn n → V →L[ℂ] V) : Prop :=
  ∀ (j : Fin n) (p : ℤ) (v : V), v ∈ (F z).fil p →
    (fderiv ℂ T z (Pi.basisFun ℂ (Fin n) j)) v -
      ∑ i, x.evalOs (b.repr (ω x.support (a i)) j) • R i v ∈ (F z).fil p

variable {ω : E.Hom N} {b : Basis (Fin n) (Z.Os x.support) (N x.support)}
    {k : ℕ} {a : Fin k → E x.support} {R : Fin k → V →ₗ[ℂ] V}
    {T : Cn n → V →L[ℂ] V}

omit [FiniteDimensional ℂ V] in
/-- Extend the finite coordinate calculation to arbitrary tangents. -/
theorem DegreeFormula.apply (hf : DegreeFormula F z x ω b a R T) (u : Cn n)
    (p : ℤ) (v : V) (hv : v ∈ (F z).fil p) :
    fderiv ℂ T z u v - ∑ i, readForm (N := N) x b (ω x.support (a i)) u • R i v ∈
      (F z).fil p := by
  have h := (F z).fil p |>.sum_mem (t := Finset.univ) (fun j _ =>
    Submodule.smul_mem _ (u j) (hf j p v hv))
  simp only [smul_sub,Finset.sum_sub_distrib,Finset.smul_sum,smul_smul] at h
  have hs : ∑ j, u j • fderiv ℂ T z (Pi.basisFun ℂ (Fin n) j) v = fderiv ℂ T z u v := by
    conv => rhs; rw [← (Pi.basisFun ℂ (Fin n)).sum_repr u, map_sum, sum_apply]
    simp
  rw [hs, Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := Finset.univ)] at h
  simp only [readForm,Finset.sum_smul]
  simpa only [mul_comm] using h

/-- Actual stalk surjectivity follows from the first jets and period immersion.
The two bases need no metric compatibility and the entries need no rank test. -/
theorem DegreeFormula.surjective (hf : DegreeFormula F z x ω b a R T)
    (ht : DegreeLift F z T) (hh : Horizontal (fun y => (F y).fil) z)
    (hi : invisible (fun y => (F y).fil) z = ⊥) : Function.Surjective (ω x.support) := by
  let := x.evalOs.toAlgebra
  have : IsLocalHom (algebraMap (Z.Os x.support) ℂ) := inferInstanceAs (IsLocalHom x.evalOs)
  let := Module.Finite.of_basis b
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.span_eq (LinearMap.range (ω x.support))]
  apply IsLocalRing.span_eq_top_of_dual_field (A := Z.Os x.support) (K := ℂ) (v := ω x.support)
  intro δ hd
  let u : Cn n := fun j => δ (b j)
  have hu : u ∈ invisible (fun y => (F y).fil) z := by
    apply ht.invisible_of_derivative hh
    intro p v hv
    have he := hf.apply u p v hv
    simpa only [u,readForm_dual x b _ δ,hd,zero_smul,Finset.sum_const_zero,sub_zero] using he
  rw [hi,Submodule.mem_bot] at hu
  exact b.ext fun j => congrFun hu j

/-- Compare the actual period representative on a nonempty open part of an
atlas chart with the given algebraic one-form. The centre is not required
to be immersive and the matrices only concern the degree column. -/
def ChartFormula {X : Type} [TopologicalSpace X] [Plots X] (A : Set X) (q : X → Flag M)
    (n : ℕ) (ω : E.Hom N) : Prop :=
  ∃ (c : Analytic.Chart X (Cn n)) (U : Set (Cn n)), IsOpen U ∧ U.Nonempty ∧
    U ⊆ c.target ∩ c.symm ⁻¹' A ∧
    ∀ z ∈ U, ∃ (x : Z.pt ℂ) (b : Basis (Fin n) (Z.Os x.support) (N x.support))
      (k : ℕ) (a : Fin k → E x.support) (R : Fin k → V →ₗ[ℂ] V),
      ∀ T, DegreeLift (q ∘ c.symm) z T →
        (∀ y, (T y).toLinearMap ∈ commutant (fixing M (fun w => (q (c.symm w)).fil) U)) →
        DegreeFormula (q ∘ c.symm) z x ω b a R T

variable {X : Type} [TopologicalSpace X] [Plots X] {A : Set X} {q : X → Flag M}

theorem ChartFormula.stalk (hf : ChartFormula A q n ω) (hh : ChartHorizontal A q)
    (hi : ChartImmersion A q) : ∃ x : Z.pt ℂ, Function.Surjective (ω x.support) := by
  obtain ⟨c,U,ho,⟨y,hy⟩,hu,hm⟩ := hf
  obtain ⟨z,hz,hc,hi'⟩ := mem_closure_iff.mp ((hi c).2 (hu hy)) U ho hy
  obtain ⟨x,b,k,a,R,hR⟩ := hm z hz
  have hF : Horizontal (fun y => ((q ∘ c.symm) y).fil) z := hh c z hc.1 hc.2
  obtain ⟨T,hT,ht⟩ := exists_degreeLift hF (ho.mem_nhds hz)
  exact ⟨x,(hR T hT ht).surjective hT hF hi'⟩

variable [IsIntegral Z]
open scoped TensorProduct

/-- Realize a selected family of Higgs contractions as one algebraic arrow
with scalar target. This does not assert that this smaller grading underlies
a variation of Hodge structure. -/
def scalarArrow (ω : E.Hom N) (he : E.VBOfRank n) : Arrow N E Z.𝒪.self where
  G := Z.𝒪.self
  p := n
  q := 1
  hE := he
  hG := by
    change (1 : Z.Line).toMod.VBOfRank 1
    exact ModSh.vbOfRank_of_freeAt (fun y => (1 : Z.Line).freeAt y) (by simp)
  θ := N.tensorLid.symm.toHom.comp ω
  ev := ModSh.Pairing.smul Z.𝒪.self
  sep := by
    intro a b h
    have e := h (1 : Z.Os (genericPoint Z))
    change Z.Os (genericPoint Z) at a b
    change (1 : Z.Os (genericPoint Z)) * a = (1 : Z.Os (genericPoint Z)) * b at e
    simpa only [one_mul] using e

theorem scalarArrow_contract (ω : E.Hom N) (he : E.VBOfRank n) (y : Z) (v : E y) :
    (Grading.last (scalarArrow ω he)).contraction y ((E.tensorLid.symm y) v) = ω y v := by
  have h := ks_apply (N.tensorLid.symm.toHom.comp ω) (ModSh.Pairing.smul Z.𝒪.self) y
    (1 : Z.Os y) v (1 : Z.Os y) (ω y v) rfl
  change _ = ((1 : Z.Os y) * 1) • ω y v at h
  rw [one_mul,one_smul] at h
  exact h

/-- The selected rank-n column itself is an isomorphism at the generic point. -/
theorem ChartFormula.bijective (hf : ChartFormula A q n ω) (hh : ChartHorizontal A q)
    (hi : ChartImmersion A q) (he : E.VBOfRank n) (hn : N.VBOfRank n) :
    Function.Bijective (ω (genericPoint Z)) := by
  obtain ⟨x,hx⟩ := hf.stalk hh hi
  let C := Grading.last (scalarArrow ω he)
  have hs : Function.Surjective (C.contraction x.support) := by
    intro m
    obtain ⟨v,rfl⟩ := hx m
    exact ⟨_,scalarArrow_contract ω he _ v⟩
  have hg := C.surjective (C.separates_of_stalk hn hs)
  have hω : Function.Surjective (ω (genericPoint Z)) := by
    intro m
    obtain ⟨w,rfl⟩ := hg m
    obtain ⟨v,rfl⟩ := (E.tensorLid.symm (genericPoint Z)).surjective w
    exact ⟨v,(scalarArrow_contract ω he _ v).symm⟩
  let : Field (Z.𝒪 (genericPoint Z)) := inferInstanceAs (Field Z.Fn)
  let := (he.vb (genericPoint Z)).finite
  let := (hn.vb (genericPoint Z)).finite
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := ω (genericPoint Z))
    (by rw [he.finrank (genericPoint Z),hn.finrank (genericPoint Z)])).mpr hω,hω⟩

end Coefficients
end Higgs
end Positive.Active
#print axioms Positive.Active.Higgs.DegreeLift.invisible_of_derivative
#print axioms Positive.Active.Higgs.exists_degreeLift
#print axioms Positive.Active.Higgs.DegreeFormula.surjective
#print axioms Positive.Active.Higgs.ChartFormula.bijective
end
