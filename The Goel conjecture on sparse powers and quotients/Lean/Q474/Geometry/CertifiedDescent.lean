import Q474.Geometry.BranchSearch
import Q474.Geometry.IdealDescent

/-! The search distinguishes the empty set, a factorization modulo the
radical, and a certificate valid on a principal open. Only the existence
of the third kind of certificate is needed at a prime ideal. -/

namespace Q474.Geometry

variable {C W R F : Type*} [CommRing R] [Field F]

abbrev BranchCode (C W : Type*) := Option (C × C) ⊕ (C × ℕ × W)

def branchResult (s : List C) (u : BranchCode C W) : ℕ × List (List C) :=
  Sum.casesOn u (fun a => Option.casesOn a (0, [])
    (fun t => (0, [t.1 :: s, t.2 :: s]))) (fun t => (t.2.1, [t.1 :: s]))

def branchTest (empty : List C → Bool) (split : List C → C × C → Bool)
    (guard : List C → C × ℕ × W →. Bool) (s : List C) (u : BranchCode C W) : Part Bool :=
  Sum.casesOn u (fun a => Part.some (Option.casesOn a (empty s) (split s))) (guard s)

theorem branchResult_primrec [Primcodable C] [Primcodable W] :
    Primrec₂ (branchResult (C := C) (W := W)) := by
  apply Primrec₂.mk
  refine Primrec.sumCasesOn Primrec.snd ?_ ?_
  · apply Primrec₂.mk
    refine Primrec.option_casesOn Primrec.snd (Primrec.const (0, [])) ?_
    apply Primrec₂.mk
    exact (Primrec.const 0).pair (Primrec.list_cons.comp
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) (Primrec.const [])))
  · apply Primrec₂.mk
    exact (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair
      (Primrec.list_cons.comp (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp Primrec.fst)) (Primrec.const []))

theorem branchTest_partrec [Primcodable C] [Primcodable W]
    {empty : List C → Bool} {split : List C → C × C → Bool}
    {guard : List C → C × ℕ × W →. Bool}
    (he : Computable empty) (hs : Computable₂ split) (hg : Partrec₂ guard) :
    Partrec₂ (branchTest empty split guard) := by
  unfold Partrec₂ branchTest
  refine Partrec.sumCasesOn_right Computable.snd ?_ ?_
  · apply Computable₂.mk
    exact Computable.option_casesOn Computable.snd (he.comp (Computable.fst.comp Computable.fst))
      (hs.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)) Computable.snd).to₂
  · exact (hg.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂

theorem certified_descent [Primcodable C] [Primcodable W] [IsNoetherianRing R]
    (p : C → R) (hp : Function.Surjective p) (z : ℕ → R →+* F)
    (empty : List C → Bool) (split : List C → C × C → Bool)
    (guard : List C → C × ℕ × W →. Bool)
    (he : Computable empty) (hs : Computable₂ split) (hg : Partrec₂ guard)
    (heq : ∀ s, empty s = true ↔ nodeRadical p s = ⊤)
    (hsq : ∀ s c d, split s (c, d) = true ↔ p c ∉ nodeRadical p s ∧
      p d ∉ nodeRadical p s ∧ p c * p d ∈ nodeRadical p s)
    (hsound : ∀ s c b w, true ∈ guard s (c, b, w) →
      p c ∉ nodeRadical p s ∧ ∀ m, nodeHit p z s m → z m (p c) ≠ 0 → m ≤ b)
    (hcomplete : ∀ s, nodeRadical p s ≠ ⊥ → (nodeRadical p s).IsPrime →
      ∃ c b w, true ∈ guard s (c, b, w)) :
    ∃ run : List C →. ℕ, Partrec run ∧ ∀ s, nodeRadical p s ≠ ⊥ →
      ∃ u ∈ run s, ∀ m, nodeHit p z s m → m ≤ u := by
  obtain ⟨g, hrec, hsearch⟩ :=
    branch_search (branchTest empty split guard) (branchTest_partrec he hs hg)
  let step := fun s => (g s).map (branchResult s)
  refine ⟨descentRun step, descentRun_partrec _ (hrec.map branchResult_primrec.to_comp),
    idealDescent_correct p z step ?_⟩
  intro s hn
  have hex : ∃ u, true ∈ branchTest empty split guard s u := by
    by_cases htop : nodeRadical p s = ⊤
    · exact ⟨.inl none, Part.mem_some_iff.mpr ((heq s).mpr htop).symm⟩
    by_cases hprime : (nodeRadical p s).IsPrime
    · obtain ⟨c, b, w, hw⟩ := hcomplete s hn hprime
      exact ⟨.inr (c, b, w), hw⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := (Ideal.not_isPrime_iff.mp hprime).resolve_left htop
    obtain ⟨c, rfl⟩ := hp x
    obtain ⟨d, rfl⟩ := hp y
    exact ⟨.inl (some (c, d)),
      Part.mem_some_iff.mpr ((hsq s c d).mpr ⟨hx, hy, hxy⟩).symm⟩
  obtain ⟨u, hu, hpos⟩ := hsearch s hex
  refine ⟨_, _, Part.mem_map (branchResult s) hu, ?_⟩
  rcases u with (_ | ⟨c, d⟩) | ⟨c, b, w⟩
  · exact Or.inl ⟨(heq s).mp (Part.mem_some_iff.mp hpos).symm, rfl⟩
  · obtain ⟨hc, hd, hcd⟩ := (hsq s c d).mp (Part.mem_some_iff.mp hpos).symm
    exact Or.inr (Or.inl ⟨c, d, hc, hd, hcd, rfl⟩)
  · obtain ⟨hc, hcut⟩ := hsound s c b w hpos
    exact Or.inr (Or.inr ⟨c, hc, rfl, hcut⟩)

end Q474.Geometry
