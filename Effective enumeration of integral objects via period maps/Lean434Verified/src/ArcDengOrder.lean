import ArcSheetTest
import DengTwist

/-! # Deng, Claim 6.2: componentwise contact orders on a regular sheet

Compute the exponent of each local meridian from the colength of the
pullback of its own boundary ideal, not just the order of their product.
In particular the finite box test works even outside the light simplex.
-/
noncomputable section
open Set Filter Topology AlgebraicGeometry CategoryTheory CategoryTheory.Limits Bridge434.Cech
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
open Positive Positive.PathGeneration Positive.TransportAdapter
open Q478.Hodge Q478.Twelve.PeriodFrames Q478.Cover Q478.Cover.BoundaryInertia
open scoped ENat
set_option maxHeartbeats 12000000
set_option synthInstance.maxSize 6500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false

namespace Positive.Active
open OrderComparison Resolved PathGeneration.LocalSystem TransverseOrders
open BoundaryDetection LogPullback Scheme.IdealSheafData

namespace Split
variable {Y Z : SchFT ℂ} {μ : Z ⟶ Y} {E : Set Y.X} {test : Arc μ E → Prop}
    (P : Split μ E test) {ι : Type} {I : ι → Y.X.IdealSheafData}
    (hs : Y.π.SNC I) (he : ∀ x, x ∈ E ↔ ∃ u, x ∈ (I u).support)

/-- The entry in the pullback multiplicity matrix at the generic point
of a fixed upstairs prime. No numbering of local coordinates is used. -/
def contact (K : Y.X.IdealSheafData) (i : Fin P.n) : ℕ :=
  ((K.comap μ.hom).colength (P.irred i).genericPoint).toNat

include hs he in
/-- A single downstairs component need not meet the image of every prime.
The zero entries of this row are allowed. -/
theorem contact_factor (u : ι) :
    (I u).comap μ.hom = ∏ i, P.J i ^ P.contact (I u) i := by
  have := P.hs.smooth
  have := LocallyOfFiniteType.isLocallyNoetherian (μ.hom ≫ Y.π)
  have hsub : (((I u).comap μ.hom).support : Set Z.X) ⊆
      ⋃ i, ((P.J i).support : Set Z.X) := by
    intro x hx
    exact Set.mem_iUnion.mpr ((P.support x).mp ((he _).mpr
      ⟨u,(mem_support_comap _ _ _).mp hx⟩))
  have hc : ((I u).comap μ.hom).IsCartier := by
    apply isCartier_of_support P.hs.isCartier hsub
    intro x
    obtain ⟨g,_,hg⟩ := (hs.isCartier u).exists_stalk (μ.hom x)
    rw [stalk_comap, hg, Ideal.map_span, Set.image_singleton]
    exact ⟨_,rfl⟩
  exact (P.hs.cartierLabels P.irred).decompose hc hsub

include hs he in
theorem contact_total [Fintype ι] :
    (boundaryIdeal E).comap μ.hom = ∏ i, P.J i ^ (∑ u, P.contact (I u) i) := by
  rw [boundaryIdeal_eq_prod hs he, Scheme.IdealSheafData.comap_prod]
  simp only [P.contact_factor hs he]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun _ _ => Finset.prod_pow_eq_pow_sum _ _ _

variable {i : Fin P.n} {b : Arc μ E}

include hs he in
/-- The sum of this column is the exact order of the trace. -/
theorem contact_trace [Fintype ι] (hb : Single P.J i b) :
    analyticOrderAt b.trace 0 = ((∑ u, P.contact (I u) i : ℕ) : ℕ∞) :=
  single_order P.hs P.support (P.contact_total hs he) hb

include hs he in
/-- Restrict the pullback of one equation to a transverse disc. -/
theorem contact_coord (hb : Single P.J i b) (u : ι) {w : Y.X.Raw}
    (hr : Y.X.RegAt b.center w) (hw : (I u).stalk b.center = Ideal.span {w b.center}) :
    analyticOrderAt (b.coord w) 0 = (P.contact (I u) i : ℕ∞) := by
  have hJ : (P.J i).stalk (b.p 0).support = Ideal.span {b.t (b.p 0).support} := by
    have hd : boundaryIdeal (μ.hom ⁻¹' E) = ∏ l, P.J l := boundaryIdeal_eq_prod P.hs P.support
    rw [← b.upstairs, hd, stalk_prod, Finset.prod_eq_single i]
    · intro l _ hl
      rw [Ideal.one_eq_top]
      exact not_ne_iff.mp fun hn => hb.2 l hl ((mem_support_iff_stalk_ne_top _).mpr hn)
    · simp
  have hi : ((I u).comap μ.hom).stalk (b.p 0).support =
      Ideal.span {b.t (b.p 0).support} ^ P.contact (I u) i := by
    rw [P.contact_factor hs he u, stalk_prod, Finset.prod_eq_single i]
    · rw [stalk_pow, hJ]
    · intro l _ hl
      have hu : (P.J l).stalk (b.p 0).support = ⊤ :=
        not_ne_iff.mp fun hn => hb.2 l hl ((mem_support_iff_stalk_ne_top _).mpr hn)
      rw [stalk_pow, hu, ← Ideal.one_eq_top, one_pow]
    · simp
  obtain ⟨A,hA⟩ := discMap_of_hol b.hol rfl
  have ht := (hA b.t b.regular).trans b.param
  have hd : deriv (A.eval (b.t (b.p 0).support)) 0 ≠ 0 := by
    rw [ht.deriv_eq, deriv_id]; exact one_ne_zero
  unfold Arc.center at hw
  rw [stalk_comap,hw,Ideal.map_span,Set.image_singleton,Ideal.span_singleton_pow] at hi
  have eq : A.eval (μ.hom.mapOs (b.p 0).support (w b.center)) =ᶠ[𝓝 (0 : ℂ)] b.coord w := by
    unfold Arc.coord
    simp only [Scheme.pt.eval_pt]
    exact hA _ (hr.map μ.hom _)
  rw [← analyticOrderAt_congr eq]
  exact A.order_of_span_pow hi ht.eq_of_nhds hd

end Split

namespace DengOrder
variable {O Y Z : SchFT ℂ} {j : O ⟶ Y} {μ : Z ⟶ Y} {ι : Type}
    {I : ι → Y.X.IdealSheafData} (hs : Y.π.SNC I)
    (he : ∀ x, x ∈ (Set.range j.hom)ᶜ ↔ ∃ u, x ∈ (I u).support)
    {test : Arc μ (Set.range j.hom)ᶜ → Prop} (P : Split μ (Set.range j.hom)ᶜ test)
    {i : Fin P.n} {b : Arc μ (Set.range j.hom)ᶜ} {n : ℕ}

include hs he in
/-- Recover the actual powers of the local axes. The embedding comes
from the chart, not a presumed ordering of the components through the centre. -/
theorem slice_contacts (hb : Single P.J i b) (F : Slice j I b n) :
    ∃ τ : Fin n ↪ ι, ∀ k, analyticOrderNatAt (F.φ k) 0 = P.contact (I (τ k)) i := by
  obtain ⟨τ,w,hw⟩ := F.branches
  refine ⟨τ, fun k => ?_⟩
  obtain ⟨hr,hg,hφ⟩ := hw k
  have h := ((F.analytic k).frequently_eq_iff_eventually_eq (b.analytic_coord hr)).mp hφ.frequently
  have eq := (analyticOrderAt_congr h).trans (P.contact_coord hs he hb _ hr hg)
  have hf : analyticOrderAt (F.φ k) 0 ≠ ⊤ := by rw [eq]; simp
  exact_mod_cast (Nat.cast_analyticOrderNatAt hf).trans eq

include hs he in
/-- On the smooth stratum upstairs, the nonzero rows are exactly the
components passing through the image of the centre, even at crossings. -/
theorem contact_pos_iff (hb : Single P.J i b) (u : ι) :
    0 < P.contact (I u) i ↔ b.center ∈ (I u).support := by
  obtain ⟨g,_,hg⟩ := (hs.isCartier u).exists_stalk b.center
  obtain ⟨w,hr,hw⟩ := Y.X.exists_regAt g
  rw [← hw] at hg
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
    ← P.contact_coord hs he hb u hr hg, (b.analytic_coord hr).analyticOrderAt_ne_zero,
    mem_support_iff_stalk_ne_top, hg, Ne, Ideal.span_singleton_eq_top]
  exact (not_iff_not.mp (by
    rw [not_not]
    exact ((μ.hom.pt (b.p 0)).eval_ne_zero_iff w)))

variable [IsOpenImmersion j.hom]

/-- For a full normal chart the coordinates enumerate *all* active labels.
We recover the permutation instead of identifying it with the input ordering. -/
theorem normal_contacts (hb : Single P.J i b) (e : Fin n ≃ Scheme.Hom.active b.center I) :
    ∃ τ : Fin n ≃ Scheme.Hom.active b.center I, ∀ k,
      analyticOrderNatAt ((normalSlice hs he b e).φ k) 0 = P.contact (I (τ k).val) i := by
  let U := normalSlice hs he b e
  obtain ⟨a,ha⟩ := slice_contacts hs he P hb U
  have mem (k) : b.center ∈ (I (a k)).support := by
    rw [← contact_pos_iff hs he P hb, ← ha, Nat.pos_iff_ne_zero,
      ← Nat.cast_ne_zero (R := ℕ∞), Nat.cast_analyticOrderNatAt (U.finite_orders hs he k)]
    exact (U.analytic k).analyticOrderAt_ne_zero.mpr (U.zero k)
  let f : Fin n → Scheme.Hom.active b.center I := fun k => ⟨a k,mem k⟩
  have inj : Function.Injective f := fun _ _ h => a.injective (congrArg Subtype.val h)
  have sur : Function.Surjective (e.symm ∘ f) :=
    Finite.injective_iff_surjective.mp (e.symm.injective.comp inj)
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨k,hk⟩ := sur (e.symm u)
    exact ⟨k,e.symm.injective hk⟩
  exact ⟨Equiv.ofBijective f ⟨inj,onto⟩,ha⟩

variable {G : Type} [Group G] {Q : FiniteImage G} {m : ℕ}
    {o : O.ratPt} {σ : FundamentalGroup O.ratPt o →* G}

/-- The finite box is larger than the set of words of total weight below `m`.
No commutativity or condition on the torsion in the kernel is needed. -/
theorem eq_one_of_box {C : Type} {k : C → ℕ} {T : (c : C) → Fin (k c) → G}
    (sep : SeparatesShortWords T m Q) (c : C) (a : Fin (k c) → ℕ)
    (ha : ∀ u, a u < m) (ker : Q.map (word (T c) a) = 1) : word (T c) a = 1 := by
  by_contra hn
  apply sep c (fun u => ⟨a u,ha u⟩) hn 1 1
  rw [one_mul,inv_one,mul_one,mul_one]
  exact ker

variable [ConnectedSpace O.X]

/-- Test an actual meridian against the finite collection of normal tuples.
Both representations are evaluated on the same word, with the same path
and the same column of pullback multiplicities. -/
theorem contact_word (hb : Single P.J i b) (red : ArcTrivial j (Q.map.comp σ) b) :
    ∃ (c : SliceTuples j I o (normalSlice hs he))
      (τ : Fin c.val.1 ≃ Scheme.Hom.active b.center I),
      let g := matrices hs he σ c
      let a := fun k => P.contact (I (τ k).val) i
      Q.map (word g a) = 1 ∧ (ArcTrivial j σ b ↔ word g a = 1) ∧
        ∀ u v, Commute (g u) (g v) := by
  let : Finite ι := hs.finite
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin (Scheme.Hom.active b.center I)
  let U := normalSlice hs he b e.symm
  obtain ⟨τ,hτ⟩ := normal_contacts hs he P hb e.symm
  let v := PathGeneration.LocalSystem.inner n U.pos
  let d := normalTorus U.cont v.property
  have := ret_ratPt_connected O
  have := ret_ratPt_locallyPathConnected O
  have := PathConnectedSpace.of_locallyPathConnectedSpace (X := O.ratPt)
  let p := PathConnectedSpace.somePath o (d 1)
  let c : SliceTuples j I o (normalSlice hs he) :=
    ⟨⟨n,basedAxes d p⟩,Z,μ,b,e.symm,v,v.property,p,rfl⟩
  refine ⟨c,τ,?_,?_,fun u v => (basedAxes_commute d p u v).map σ⟩
  · have h := (clean_iff_slice_word hs he U v.property p).mp (red.clean hs he)
    rw [map_word]
    rw [funext hτ] at h
    exact h
  · rw [← clean_iff_arcTrivial hs he, clean_iff_slice_word hs he U v.property p,
      funext hτ]
    rfl

/-- A transverse meridian is killed if its entire column lies in the
separated box. In particular, a large sum by itself need not be an obstruction. -/
theorem trivial_of_box (sep : SeparatesShortWords (matrices hs he σ) m Q)
    (red : ArcTrivial j (Q.map.comp σ) b) (hb : Single P.J i b)
    (low : ∀ u, P.contact (I u) i < m) : ArcTrivial j σ b := by
  obtain ⟨c,τ,hq,iff,_⟩ := contact_word hs he P hb red
  exact iff.mpr (eq_one_of_box sep c _ (fun k => low (τ k).val) hq)

/-- The stronger inertia built into `Twisted` even allows a common return
power up to `m`. Individual final powers may then be much larger than `m`. -/
theorem trivial_of_box_pow (inertia : PreservesInertia (matrices hs he σ) m Q)
    (red : ArcTrivial j (Q.map.comp σ) b) (hb : Single P.J i b)
    {d : ℕ} (hd : d ≤ m) (a : ι → ℕ) (low : ∀ u, a u < m)
    (eq : ∀ u, P.contact (I u) i = a u * d) : ArcTrivial j σ b := by
  obtain ⟨c,τ,hq,iff,hc⟩ := contact_word hs he P hb red
  let t := fun k => a (τ k).val
  have hp : word (matrices hs he σ c) (fun k => P.contact (I (τ k).val) i) =
      word (matrices hs he σ c) t ^ d := by
    rw [word_pow _ _ _ hc]
    exact congrArg (word _) (funext fun k => eq (τ k).val)
  apply iff.mpr
  rw [hp] at hq ⊢
  apply ((inertia c t (fun k => low (τ k).val)).fixed_iff (Or.inl hd) 1 1).mp
  simpa only [one_mul,inv_one,mul_one] using hq

/-- At the endpoint of the simplex either we are still inside the box,
or the only nonzero exponent is `m`. In the second case test the `m`-th
power of the corresponding unit vector, not the exponent `m` in the box. -/
theorem trivial_of_sum_le [Fintype ι] (hm : 1 < m)
    (inertia : PreservesInertia (matrices hs he σ) m Q)
    (red : ArcTrivial j (Q.map.comp σ) b) (hb : Single P.J i b)
    (bound : (∑ u, P.contact (I u) i) ≤ m) : ArcTrivial j σ b := by
  classical
  let a := fun u => P.contact (I u) i
  by_cases small : ∀ u, a u < m
  · exact trivial_of_box hs he P inertia.separates red hb small
  obtain ⟨u,hu⟩ := not_forall.mp small
  have big := le_of_not_gt hu
  have sum := Finset.sum_erase_add Finset.univ a (Finset.mem_univ u)
  change (∑ u, a u) ≤ m at bound
  let δ := fun v => if v = u then 1 else 0
  refine trivial_of_box_pow hs he P inertia red hb le_rfl δ (fun v => ?_) (fun v => ?_)
  · unfold δ; split <;> omega
  · change a v = δ v * m
    by_cases hv : v = u
    · subst v; rw [show δ u = 1 from ite_eq_left rfl,one_mul]; omega
    · have h := Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hv,Finset.mem_univ v⟩)
      rw [show δ v = 0 from ite_eq_right hv,zero_mul]; omega

/-- Claim 6.2 for the original representation restricted to an actual
sheet. Only the finite-box separation and the pullback square are used;
there is no torsion-free kernel, active-divisor or inertia hypothesis. -/
theorem restriction_of_low {A C : SchFT ℂ} {π : A ⟶ O} {w : C ⟶ Z}
    (sep : SeparatesShortWords (matrices hs he σ) m Q) (real : Realizes σ Q π)
    (v : C ⟶ A) (pb : IsPullback (v ≫ π).hom w.hom j.hom μ.hom) (hb : Single P.J i b)
    (low : analyticOrderAt b.trace 0 < (m : ℕ∞))
    {R s : ℝ} {L : ℂ → C.ratPt} (hl : ContinuousOn L (punctured R))
    (hL : ∀ z ∈ punctured R, (w.pt (L z)).val = b.p z) (hs₀ : 0 < s) (hsR : s < R)
    {a : C.ratPt} (q : Path o ((v ≫ π).pt a)) (p : Path a (L s)) :
    Disc.monodromy (restrictRep σ ⟨(v ≫ π).pt,(v ≫ π).continuous_pt _⟩ (a := a) q)
      hl hs₀ hsR p = 1 := by
  let : Finite ι := hs.finite
  let : Fintype ι := Fintype.ofFinite ι
  rw [P.contact_trace hs he hb, Nat.cast_lt] at low
  have red := RegularLift.reduced_trivial real v rfl pb b
  have h := trivial_of_box hs he P sep red hb (fun u =>
    (Finset.single_le_sum (f := fun k => P.contact (I k) i)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)).trans_lt low)
  rw [Disc.monodromy_restrict]
  refine (arcTrivial_iff_disc _ ?_ hs₀ hsR _).mp h
  have hc : w ≫ μ = (v ≫ π) ≫ j := SFT.Hom.ext pb.w.symm
  intro z hz
  change (((v ≫ π) ≫ j).pt (L z)).val = _
  rw [← hc]
  exact congrArg μ.hom.pt (hL z hz)

end DengOrder

attribute [local instance] discreteGL discreteGL_spec SelectedFrame.Restriction.top
attribute [local instance] WindowCompletion.sm WindowCompletion.integral WindowCompletion.proj
  WindowCompletion.inc FinitePatch.ne FinitePatch.inc FinitePatch.onto FinitePatch.et
  FinitePatch.sm FinitePatch.qp FinitePatch.fin FinitePatch.irr FinitePatch.aff
  FinitePatch.smT FinitePatch.affT

namespace SelectedFrame.Restriction.Twisted
variable {S' S₀ : Scheme.{0}} {R : Atlas S'} {R₀ : Atlas S₀}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {M : Model E} {G H : Type} [Group G] [Countable G] [MulAction G (Flag M)]
    [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H] [DistribMulAction G H]
    [SMulCommClass G ℝ H] {J₀ : ComplexAtlas R₀}
    {L : ∀ x : J₀.obj.ratPt, LiftGerm (Flag M) x}
    {J : ComplexAtlas R} {f : J.obj ⟶ J₀.obj} {P : FinitePatch J}
    {F : SelectedFrame G H L f P} {r : F.Restriction} {W : WindowCompletion P.O}
    {D : W.T.X.Line} {l : ℕ} (T : r.Twisted W D l) {i : Fin T.B.boundary.n}
    {b : Arc T.B.μ (Set.range W.j.hom)ᶜ}

/-- This is the unreduced meridian, with the given model's numbering. -/
theorem trivial_of_contact_box (hb : Single T.B.boundary.J i b)
    (low : ∀ u, T.B.boundary.contact (W.tori.I u) i < (l + 1) * T.s) :
    ArcTrivial W.j r.monodromy b :=
  DengOrder.trivial_of_box W.tori.hs W.tori.support T.B.boundary T.inertia.separates
    (RegularLift.reduced_trivial T.real T.B.v rfl T.B.square b) hb low

/-- Including equality, using the stronger finite quotient of `Twisted`.
The threshold one is excluded because its box contains no unit vectors. -/
theorem trivial_of_trace_le (hm : 1 < (l + 1) * T.s) (hb : Single T.B.boundary.J i b)
    (low : analyticOrderAt b.trace 0 ≤ (((l + 1) * T.s : ℕ) : ℕ∞)) :
    ArcTrivial W.j r.monodromy b := by
  rw [T.B.boundary.contact_trace W.tori.hs W.tori.support hb, Nat.cast_le] at low
  exact DengOrder.trivial_of_sum_le W.tori.hs W.tori.support T.B.boundary hm T.inertia
    (RegularLift.reduced_trivial T.real T.B.v rfl T.B.square b) hb low

private theorem nontrivial (hi : i ∈ T.B.boundary.selected) (hb : Single T.B.boundary.J i b) :
    ¬ ArcTrivial W.j r.monodromy b := by
  intro h
  apply (r.selected_iff_not_atlasArc T.B hb).mp hi
  apply (atlasArc_iff F.B F.C.covering F.C.laws r.hv r.comparison r.o b).mpr
  exact (trivial_iff_fixed F.C.deck F.C.equivariant F.C.covering F.C.laws r.hv
    r.comparison r.chains r.x b).mp h

/-- An active exceptional prime has a *single* downstairs branch of large
contact. The old total-order inequality alone does not imply this. -/
theorem selected_contact (hi : i ∈ T.B.boundary.selected) :
    ∃ u, (l + 1) * T.s ≤ T.B.boundary.contact (W.tori.I u) i := by
  obtain ⟨c,hc⟩ := T.B.boundary.realized i
  by_contra! h
  exact T.nontrivial hi hc (T.trivial_of_contact_box hc h)

/-- A coordinate-free version: one individual ideal already contains the
required multiplicity along the prime, everywhere on it. -/
theorem selected_factor (hi : i ∈ T.B.boundary.selected) :
    ∃ u, (W.tori.I u).comap T.B.μ.hom ≤ T.B.boundary.J i ^ ((l + 1) * T.s) := by
  obtain ⟨u,hu⟩ := T.selected_contact hi
  refine ⟨u,?_⟩
  rw [T.B.boundary.contact_factor W.tori.hs W.tori.support u]
  have hd : T.B.boundary.J i ^ ((l + 1) * T.s) ∣
      ∏ k, T.B.boundary.J k ^ T.B.boundary.contact (W.tori.I u) k :=
    dvd_trans (pow_dvd_pow _ hu) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  obtain ⟨K,hK⟩ := hd
  rw [hK,le_iff_stalk]
  intro x
  rw [stalk_mul]
  exact Ideal.mul_le_left

/-- Strict improvement of `T.B.ram` on this very sheet. In particular,
we do not assume the inequality for the selected divisor in the argument. -/
theorem ram_succ (hm : 1 < (l + 1) * T.s) :
    (boundaryIdeal (Set.range W.j.hom)ᶜ).comap T.B.μ.hom ≤
      boundaryIdeal T.B.boundary.divisor ^ ((l + 1) * T.s + 1) := by
  classical
  apply ideal_le T.B.μ.hom T.B.boundary.hs
    (T.B.boundary.contact_total W.tori.hs W.tori.support)
    (Function.Embedding.subtype T.B.boundary.selected)
  intro u
  obtain ⟨c,hc⟩ := T.B.boundary.realized u.val
  apply Nat.succ_le_of_lt
  apply lt_of_not_ge
  intro h
  apply T.nontrivial u.property hc
  apply T.trivial_of_trace_le hm hc
  rw [T.B.boundary.contact_trace W.tori.hs W.tori.support hc, Nat.cast_le]
  exact h

/-- Even at an upstairs crossing, every point over the maximal tested
boundary lies on a selected prime with one high-contact base branch. -/
theorem factor_at_maxBoundary {x : T.B.Z.X} (hx : T.B.μ.hom x ∈ F.maxBoundary W.tori) :
    ∃ (i : Fin T.B.boundary.n) (u : Fin W.tori.n), i ∈ T.B.boundary.selected ∧
      x ∈ (T.B.boundary.J i).support ∧
      (W.tori.I u).comap T.B.μ.hom ≤ T.B.boundary.J i ^ ((l + 1) * T.s) := by
  obtain ⟨i,hi⟩ := T.B.preimage_subset_of_discTest (F.maxBoundary_discTest W.tori)
    (F.maxBoundary_snc W.tori).nc (F.maxBoundary_off W.tori)
    (show x ∈ T.B.μ.hom ⁻¹' F.maxBoundary W.tori from hx)
  obtain ⟨u,hu⟩ := T.selected_factor i.property
  exact ⟨i.val,u,i.property,hi,hu⟩

/-- One copy of the base boundary removes the logarithmic poles up to
exponent `m+1`. The compared line need not be the line fixing the twist. -/
theorem canonical_comparison (hm : 1 < (l + 1) * T.s)
    {k : ℕ} (hk : k ≤ (l + 1) * T.s + 1) {A : W.T.X.Line}
    (cmp : T.B.Comparison A k) :
    Approximable (canonical (T.B.μ.hom ≫ W.T.π) ^ k /
      T.B.μ.hom.lineMap (A / boundaryLine (Set.range W.j.hom)ᶜ)) := by
  have := T.B.integral
  have he : Eff (T.B.μ.hom.lineMap (boundaryLine (Set.range W.j.hom)ᶜ) /
      boundaryLine T.B.boundary.divisor ^ k) := by
    apply effective_of_ideal T.B.μ.hom W.snc.nc T.B.boundary.crossings (exists_off_snc T.B.snc)
    refine (T.ram_succ hm).trans ?_
    rw [le_iff_stalk]
    intro x
    rw [stalk_pow,stalk_pow]
    exact Ideal.pow_le_pow_right hk
  unfold SheetModel.Comparison at cmp
  have h := cmp.mul_eff he
  rw [logCanonical,mul_pow,div_mul_div_comm,mul_right_comm,mul_div_mul_comm,div_self',mul_one] at h
  rw [map_div,div_div_eq_mul_div]
  exact h

/-- A downstairs section on the maximal tested boundary is sufficient:
no comparison or extra condition on the exceptional components is input. -/
theorem canonical_of_maxBoundary (hm : 1 < (l + 1) * T.s)
    {k : ℕ} (hk : k ≤ (l + 1) * T.s + 1) {A : W.T.X.Line}
    (sec : QEff (logCanonical W.T.π (F.maxBoundary W.tori) ^ k / A)) :
    Approximable (canonical (T.B.μ.hom ≫ W.T.π) ^ k /
      T.B.μ.hom.lineMap (A / boundaryLine (Set.range W.j.hom)ᶜ)) :=
  T.canonical_comparison hm hk (T.B.comparison_of_discTest_qEff
    (F.maxBoundary_discTest W.tori) (F.maxBoundary_snc W.tori).nc
    (F.maxBoundary_off W.tori) sec)

#print axioms canonical_of_maxBoundary
#print axioms trivial_of_contact_box
#print axioms trivial_of_trace_le
#print axioms selected_contact
#print axioms selected_factor
#print axioms ram_succ
#print axioms factor_at_maxBoundary
#print axioms canonical_comparison
end SelectedFrame.Restriction.Twisted
#print axioms Split.contact_factor
#print axioms Split.contact_total
#print axioms Split.contact_trace
#print axioms Split.contact_coord
#print axioms DengOrder.slice_contacts
#print axioms DengOrder.contact_pos_iff
#print axioms DengOrder.normal_contacts
#print axioms DengOrder.eq_one_of_box
#print axioms DengOrder.contact_word
#print axioms DengOrder.trivial_of_box
#print axioms DengOrder.trivial_of_box_pow
#print axioms DengOrder.trivial_of_sum_le
#print axioms DengOrder.restriction_of_low
end Positive.Active
end
