import Q474.Geometry.LineSemi

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory
open OAI.NumberTheory.Transcendence.Effective OAI.NumberTheory.EffectiveVojta
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Comparison
open OAI.NumberTheory.Transcendence.Arith
open Q474.Decision Q474.Decision.FieldCode

namespace Q474.Geometry
open ProjectiveTest AGFrame
noncomputable section
attribute [local instance] effective_geometry IsProjective.isProper
attribute [local effect] shapeN targetData targetArity shapes projData finShape_data
set_option synthInstance.maxSize 4000

variable {K : Type} [Field K] [NumberField K] {Y : SchFT K} {n m : ℕ}

def lineTuple (J : Y.X.IdealSheafData) (P : Patch Y.π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K) : Prop :=
  ∃ (r : projectiveArrow Y n) (u : projectiveArrow Y m),
    lineTest J r u ∧
    PolynomialTuple P (fun i => (arrowMap r).rawMap (PSpace.X i)) b ∧
    PolynomialTuple P (fun i => (arrowMap u).rawMap (PSpace.X i)) c

theorem lineTuple_iff (J : Y.X.IdealSheafData) (P : Patch Y.π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K) :
    lineTuple J P b c ↔
    ∃ (M : Y.X.Line) (r : Fin n → Y.X.Raw) (u : Fin m → Y.X.Raw),
      (OAI.NumberTheory.Vojta.Geometry.logCanonical Y.π J.support * M).Generates r ∧
      M.Generates u ∧ PolynomialTuple P r b ∧ PolynomialTuple P u c := by
  rw [generated_pair_iff]
  constructor
  · rintro ⟨r,u,hr,hu,hv⟩
    exact ⟨arrowMap r,arrowMap u,hr,hu,hv⟩
  · rintro ⟨r,u,hr,hu,hv⟩
    refine ⟨liftArrow Y r,liftArrow Y u,?_⟩
    unfold lineTest arrowLine
    rw [arrowMap_lift,arrowMap_lift]
    exact ⟨hr,hu,hv⟩

set_option maxHeartbeats 2500000 in
theorem semi_lineTuple :
    Can (ALL (K : Type) [Field K] [NumberField K] [ERep K], enumField K ⟶ₑ ESCH K Y,
      INPUT (J : Y.X.IdealSheafData) (t : Shape) (g : Y ⟶ target t (base (Sp K)))
        (j : Fin t.n) (n m : ℕ) (b : Fin n → MvPolynomial (Fin t.n) K)
        (c : Fin m → MvPolynomial (Fin t.n) K),
      ALL [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
        (hg : IsClosedImmersion g.hom) (_ : HasNormalCrossings J),
      semi (lineTuple J ((shapeEmbedding g hg).patch j) b c)) := by
  have lt := line_semi
  unfold LineSemi at lt
  eff_intro' K Y J t g j n m b c hg nc
  unfold lineTuple
  eff_apply can_semi_exists
  · eff
  eff_intro r
  eff_apply can_semi_exists
  · eff
  eff_intro u
  eff_apply can_semi_and
  · eff_apply lt K Y J t g n m r u inferInstance inferInstance inferInstance hg nc <;> eff
  eff_intro _
  eff_apply can_semi_and
  · eff_apply semi_arrow_tuple K Y t n g r j b hg <;> eff
  eff_intro _
  eff_apply semi_arrow_tuple K Y t m g u j c hg <;> eff

theorem tuple_height {P : Patch Y.π} {r : Fin n → Y.X.Raw} {M : Y.X.Line}
    (hr : M.Generates r) {b : Fin n → MvPolynomial (Fin P.n) K}
    (hb : PolynomialTuple P r b) (y : Y.X.pt K)
    (hy : Y.π.pt y = Sp.pt (RingHom.id K)) (hp : y.support ∈ P.U) :
    (fun i => (b i).eval (P.ev y)) ≠ 0 ∧
    projectiveHeight (fun i => y.eval (r i)) = projectiveHeight (fun i => (b i).eval (P.ev y)) := by
  obtain ⟨u,hu⟩ := hb y hy hp
  have he : (fun i => (b i).eval (P.ev y)) = fun i => u.val * y.eval (r i) := funext hu
  rw [he]
  refine ⟨?_,(projectiveHeight_mul (Set.finite_range _) u.ne_zero).symm⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (nonzero_values y hr)
  exact fun h => mul_ne_zero u.ne_zero hi (congrFun h i)

def lineRealizes (a : K) (J : Y.X.IdealSheafData) (P : Patch Y.π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K)
    (v : HeightCode) : Prop :=
  ∃ H : Presentation (FixedRank.logCanonicalBundle Y.π J), H.Realizes (𝟙 Y.X) P a v ∧
    ∀ y : Y.X.pt K, Y.π.pt y = Sp.pt (RingHom.id K) → y.support ∈ P.U →
      (fun i => (b i).eval (P.ev y)) ≠ 0 ∧ (fun i => (c i).eval (P.ev y)) ≠ 0 ∧
      H.height y = projectiveHeight (fun i => (b i).eval (P.ev y)) -
        projectiveHeight (fun i => (c i).eval (P.ev y))

set_option maxHeartbeats 2000000 in
theorem line_realizes [IsIntegral Y.X] [Smooth Y.π] [IsProjective Y.π]
    (a : K) (J : Y.X.IdealSheafData) (P : Patch Y.π)
    (b : Fin n → MvPolynomial (Fin P.n) K) (c : Fin m → MvPolynomial (Fin P.n) K)
    (nc : HasNormalCrossings J) (h : lineTuple J P b c)
    (ps qs : List Poly) (hp : ps.map (fun p => p.val a P.n) = List.ofFn b)
    (hq : qs.map (fun p => p.val a P.n) = List.ofFn c) :
    lineRealizes a J P b c (Recipe.literal [] ps,Recipe.literal [] qs) := by
  obtain ⟨M,r,u,hr,hu,hb,hc⟩ := (lineTuple_iff J P b c).mp h
  obtain ⟨H,hH,he⟩ := ordered_recipe (𝟙 Y.X) P a (FixedRank.represents_logCanonicalBundle Y.π nc)
    r u hr hu ps qs (hb.encode a ps hp) (hc.encode a qs hq)
  refine ⟨H,hH,?_⟩
  intro y hy hP
  obtain ⟨h₁,e₁⟩ := tuple_height hr hb y hy hP
  obtain ⟨h₂,e₂⟩ := tuple_height hu hc y hy hP
  exact ⟨h₁,h₂,by rw [he K y,e₁,e₂]⟩

end
end Q474.Geometry

