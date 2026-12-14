import Q476.AlgoDecompose
import Q476.AlgoLoci
import Q476.NormalNoetherian

/-! A bound on the separating degrees suffices to construct all component
tests. The geometric decomposition used to prove the bound stays in Prop. -/
namespace Q476.Algo

open scoped Q476.Algo.Zariski
open TopologicalSpace

variable {K : Type*} [Field K] {d : ℕ}

/-- The finite family certifying the bound is not passed to the algorithm. -/
def HasCurveBound (F : DNF (Fin d) K) (N : ℕ) : Prop :=
  ∃ (n : ℕ) (part : Fin n → Set (NormalPoint K d)) (D : Fin n → ℕ),
    (∀ y : NormalPoint K d, DNF.Holds F y.val ↔ ∃ c, y ∈ part c) ∧
    (∀ c, IsPreirreducible (part c)) ∧
    (∀ c, ∃ y ∈ part c, ∀ b, b ≠ c → y ∉ part b) ∧
    (∀ b y, y ∉ part b → ∃ p : MvPolynomial (Fin d) K, ∃ m ≤ D b,
      p.IsHomogeneous m ∧ MvPolynomial.eval y.val p ≠ 0 ∧
        ∀ x ∈ part b, MvPolynomial.eval x.val p = 0) ∧
    (∑ b, D b) ≤ N ∧
    ∀ c, topologicalKrullDim (part c) ≤ 1

variable [DecidableEq K] [Encodable K] [CharZero K] [IsAlgClosed K]
  (F : DNF (Fin d) K)
  (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
  (N : ℕ)

def decomposed : Fin (decompose F normal N).length → DNF (Fin d) K :=
  (decompose F normal N).get

theorem decomposed_iff (hbound : HasCurveBound F N) (x : NormalPoint K d) :
    DNF.Holds F x.val ↔ ∃ c, DNF.Holds (decomposed F normal N c) x.val := by
  obtain ⟨n,part,D,hcover,hirr,hmin,hsep,hN,_⟩ := hbound
  obtain ⟨hsound,hcomplete⟩ := decompose_correct F normal N part hcover hirr hmin D hsep hN
  rw [hcover]
  constructor
  · rintro ⟨c,hc⟩
    obtain ⟨G,hG,hpart⟩ := hcomplete c
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hG
    exact ⟨i,(hpart x).mpr hc⟩
  · rintro ⟨i,hi⟩
    obtain ⟨c,hc⟩ := hsound _ (List.get_mem _ i)
    exact ⟨c,(hc x).mp hi⟩

theorem decomposed_curve (hbound : HasCurveBound F N) (i : Fin (decompose F normal N).length) :
    let S := {p : NormalPoint K d | DNF.Holds (decomposed F normal N i) p.val}
    IsClosed S ∧ IrreducibleSpace S ∧ topologicalKrullDim S ≤ 1 := by
  obtain ⟨n,part,D,hcover,hirr,hmin,hsep,hN,hdim⟩ := hbound
  obtain ⟨c,hc⟩ := (decompose_correct F normal N part hcover hirr hmin D hsep hN).1
    _ (List.get_mem _ i)
  have eq : {p : NormalPoint K d | DNF.Holds (decomposed F normal N i) p.val} = part c :=
    Set.ext hc
  dsimp only
  rw [eq]
  obtain ⟨p,hp,_⟩ := hmin c
  refine ⟨?_, Subtype.irreducibleSpace ⟨⟨p,hp⟩,hirr c⟩, hdim c⟩
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro y hy
  obtain ⟨q,m,_,hq,hne,hvan⟩ := hsep c y hy
  refine ⟨_, ?_, isOpen_homogeneous_ne hq, hne⟩
  exact fun z hz hzc => hz (hvan z hzc)

def decomposedLoci (charts : List (Fin d → PolyExpr (Fin d) K))
    (F : DNF (Fin d) K)
    (normal : ∀ x, DNF.Holds F x → ∃ i : Fin d, x i = 1 ∧ ∀ j < i, x j = 0)
    (N : ℕ) (hbound : HasCurveBound F N) (surface : Set (NormalPoint K d))
    (hom : ∀ chart ∈ charts, ∃ n : ℕ, ∀ j, (chart j).toMv.IsHomogeneous n)
    (agree : ∀ chart ∈ charts, ∀ p ∈ surface, ∀ h : chartValue chart p.val ≠ 0,
      projectiveStep charts p = some (decode ⟨chartValue chart p.val, h⟩))
    (stable : ∀ p ∈ surface, ∀ q, projectiveStep charts p = some q → q ∈ surface)
    (inside : ∀ p : NormalPoint K d, DNF.Holds F p.val → p ∈ surface) :
    ProjectiveLoci charts (decomposed F normal N) where
  surface := surface
  homogeneous := hom
  agree := agree
  stable := stable
  inside c p hp := inside p ((decomposed_iff F normal N hbound p).mpr ⟨c,hp⟩)
  closed c := (decomposed_curve F normal N hbound c).1
  irreducible c := (decomposed_curve F normal N hbound c).2.1
  noetherian c := by
    letI : NoetherianSpace (NormalPoint K d) := Zariski.normalNoetherian
    exact NoetherianSpace.set {p : NormalPoint K d | DNF.Holds (decomposed F normal N c) p.val}
  dim c := (decomposed_curve F normal N hbound c).2.2

end Q476.Algo
