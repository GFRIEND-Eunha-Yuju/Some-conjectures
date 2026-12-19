import GenusBalanced40

/-! # Uniform regularization with variable marked line

The boxes and the cost of passing between them are fixed *before* the
line bundle is chosen. Only the frames on those boxes, background potential
and translation scale are allowed to depend on the member of the family.
This distinction lets the rounded exponents vary without a common denominator.
-/
noncomputable section
open AlgebraicGeometry CategoryTheory Limits Module Filter Topology Function
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Analytic
open OAI.NumberTheory.Transcendence.Analytic.Kahler
open OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
open OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Vojta.Geometry.Volume
set_option autoImplicit false
set_option synthInstance.maxSize 8500
set_option synthInstance.maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000

namespace Positive.Active.Deng.SatSingular.Translate
open Scheme.IdealSheafData
open private good_frame frame_product background from DengSatSingular
open private Paid Paid.cont Paid.shift peak Box Box.mk Box.b Box.K Box.g Box.hg Box.paid
  combine good_one fixed Data Data.mk Data.regularize from GenusBalanced40
attribute [local instance] IsProjective.isProper
variable {Z : SchFT ℂ} [Smooth Z.π] [IsProjective Z.π] [IsIntegral Z.X]
  {D : Set Z.X} {N : ℕ → Z.X.Line} {d : ℕ}

omit [IsIntegral Z.X] in
private theorem common_boxes (hp : Numerical.Pure Z.π d) (B : Z.X.Line)
    (H : ∀ x : Z.ratPt, ∃ U ∈ 𝓝 x, ∀ n : ℕ, ∃ f,
      ∀ y ∈ U, (frames (Z.holLine cxPt (N n))).frame f y) :
    ∃ (ι : Type) (_ : Finite ι) (p : ι → Box Z 1 B d), (∀ x, ∃ i, 0 < (Box.b (p i)) x) ∧
      ∀ n i, ∃ f, ∀ y ∈ (Box.K (p i)), (frames (Z.holLine cxPt (N n))).frame f y := by
  classical
  have aux (x : Z.ratPt) : ∃ p : Box Z 1 B d, 0 < (Box.b p) x ∧
      ∀ n, ∃ f, ∀ y ∈ (Box.K p), (frames (Z.holLine cxPt (N n))).frame f y := by
    obtain ⟨U,hU,hu⟩ := H x
    have he := Z.π.hasDim_an x
    rw [hp] at he
    obtain ⟨e,hx⟩ := he
    obtain ⟨f,hf⟩ := (frames (Z.holLine cxPt 1)).cover x
    obtain ⟨g,hg⟩ := (frames (Z.holLine cxPt B)).cover x
    obtain ⟨K,hK,hc,hsub⟩ := exists_mem_nhds_isClosed_subset ((e.open_source.eventually_mem hx).and
      (((frames _).persist hf).and (((frames _).persist hg).and (eventually_mem_set.mpr hU))))
    obtain ⟨b,hb,eq,neg⟩ := peak x isOpen_interior (mem_interior_iff_mem_nhds.mpr hK)
    have ht : ∃ a : ℝ, 0 < a ∧ ∀ z ∉ interior K, b z + a ≤ 0 := by
      by_cases h : (interior K)ᶜ.Nonempty
      · obtain ⟨y,hy,hm⟩ := isOpen_interior.isClosed_compl.isCompact.exists_isMaxOn h (Paid.cont hb).continuousOn
        exact ⟨-b y,neg_pos.mpr (neg y hy),fun z hz ↦ by linarith [show b z ≤ b y from hm hz]⟩
      · exact ⟨1,one_pos,fun z hz ↦ (h ⟨z,hz⟩).elim⟩
    obtain ⟨a,ha,hb'⟩ := ht
    refine ⟨Box.mk e K hc (fun _ hz ↦ (hsub hz).1) f g (fun _ hz ↦ (hsub hz).2.1) (fun _ hz ↦ (hsub hz).2.2.1)
      _ (Paid.shift hb a) (fun z hz ↦ by by_contra hn; exact not_lt_of_ge (hb' z hn) hz),by simpa [eq] using ha,?_⟩
    intro n
    obtain ⟨v,hv⟩ := hu n
    exact ⟨v,fun y hy ↦ hv y (hsub hy).2.2.2⟩
  choose p h using aux
  obtain ⟨s,-,hcov⟩ := isCompact_univ.elim_nhds_subcover (fun x ↦ {z | 0 < (Box.b (p x)) z})
    (fun x _ ↦ (isOpen_lt continuous_const (Paid.cont (Box.paid (p x)))).mem_nhds (h x).1)
  refine ⟨↥s,inferInstance,fun i ↦ p i.val,fun x ↦ ?_,fun n i ↦ (h i.val).2 n⟩
  obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  exact ⟨⟨i,hi⟩,hx⟩

/-- Changing line bundles (not merely powers of one line) with common frame
neighbourhoods and uniformly bounded polar cost admit a single edge twist. -/
theorem fixed_edge_family (hd : OAI.NumberTheory.Vojta.Geometry.SNC Z.π D)
    (H : ∀ x : Z.ratPt, ∃ U ∈ 𝓝 x, ∀ n : ℕ, ∃ f,
      ∀ y ∈ U, (frames (Z.holLine cxPt (N n))).frame f y)
    (P : ∀ n, ∃ ρ, (∀ y : Z.ratPt, y.val.support ∉ D →
      Good (frames (Z.holLine cxPt (boundaryLine D * N n))) ρ y) ∧
      ∀ y : Z.ratPt, y.val.support ∈ D → ∀ u, (frames (Z.holLine cxPt (boundaryLine D * N n))).frame u y →
        Tendsto (fun z ↦ ρ z - lns (u z)) (away D y) atBot ∧
        ∀ a : Equation D y, ∃ C : ℝ, ∀ᶠ z in away D y, 3 * Real.log (a.radius z) - C ≤ ρ z - lns (u z)) :
    ∃ T : Z.X.Line, ∀ n, ∃ (U : Set Z.ratPt) (ψ : Z.ratPt → ℝ), IsOpen U ∧
      (∀ y : Z.ratPt, y.val.support ∈ D → y ∈ U) ∧
      ∀ y ∈ U, Good (frames (Z.holLine cxPt (T * N n))) ψ y := by
  obtain ⟨d,hp⟩ := Numerical.exists_pure Z.π
  obtain ⟨ι,hfin,p,hp',hfam⟩ := common_boxes hp (boundaryLine D) H
  obtain ⟨m,hm⟩ := fixed p hp'
  obtain ⟨T,τ,_,ht⟩ := combine (fun i ↦ (Box.b (p i))) (fun i ↦ (Box.paid (p i)))
  let τ' := fun z ↦ (m:ℝ) * τ z
  have ht' (i) (x) : Good (frames (Z.holLine cxPt (T^m))) (fun z ↦ τ' z + m * (Box.b (p i)) z) x := by
    have h := (good_one (Z := Z) x).mulPow (ht i x) m
    rw [map_one,one_mul,← map_pow] at h
    exact h.congr (.of_forall fun z ↦ by unfold τ'; ring)
  refine ⟨T^m * boundaryLine D,fun n ↦ ?_⟩
  obtain ⟨ρ,hρ,hpole⟩ := P n
  choose u hu using hfam n
  let L := Z.holLine cxPt (boundaryLine D * N n)
  let f := fun i ↦ (Box.g (p i)) * u i
  have hf (i) (x) (hx : x ∈ (Box.K (p i))) : (frames L).frame (f i) x := by
    have h := frame_product ((Box.hg (p i)) _ hx) (hu i _ hx) 1
    rw [pow_one, pow_one] at h
    unfold L; rw [map_mul]; exact h
  obtain ⟨B,σ,ν,hσ,hν⟩ := background (boundaryLine D * N n)
  have hcont (i) (x) (hx : x ∈ (Box.K (p i))) : ContinuousAt (fun z ↦ lns (f i z) - (ν z - σ z)) x := by
    have hv := hν x
    rw [map_mul] at hv
    exact (((hσ x).mul (good_frame (hf i x hx))).diff hv).congr (.of_forall fun z ↦ by ring)
  let a : Data p D m := Data.mk hd L f hf (fun z ↦ ν z - σ z) hcont ρ hρ
    (fun i x hx h ↦ (hpole x h _ (hf i x hx)).1) (fun i x hx h ↦ (hpole x h _ (hf i x hx)).2) hp' hm
  obtain ⟨ψ,hψ⟩ := Data.regularize a (Z.holLine cxPt (T^m)) τ' ht'
  rw [mul_assoc,map_mul]
  exact ⟨interior {y | Good (frames (Z.holLine cxPt (T^m) * L)) ψ y},ψ,isOpen_interior,
    fun y hy ↦ mem_interior_iff_mem_nhds.mpr (hψ y hy),fun _ hy ↦ interior_subset hy⟩

#print axioms fixed_edge_family
end Positive.Active.Deng.SatSingular.Translate
end
