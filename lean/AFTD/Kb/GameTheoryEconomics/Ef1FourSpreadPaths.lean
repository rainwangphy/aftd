import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Ef1MinimumSpread
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyEnvelope
import AFTD.Kb.GameTheoryEconomics.Ef1FourVacancyLayers
import AFTD.Kb.GameTheoryEconomics.Ef1EnvelopeTransfer

/-!
# ef1_four_spread_paths

Topic: fair_division   Node: 21237fd8b025

Provenance: helper lemma. For ef1_four_vacancy_second_round, OP-4560, Open Question 1 of https://www.cs.toronto.edu/~nisarg/papers/ef1-three-agents.pdf. The paper proves EF1 for three agents. See also the common ranking result https://rainwangphy.github.io/aftd-platform/blog/2026-12-27-op-4560-9/.

If the second vacancy round fails for three arbitrary observers, there is one binary fourth observer who blocks both the given profile and a natural number profile minimizing the sum of the widths of the common score intervals at the bundles. This minimum is positive. In that one minimizing profile, for every collection of true strict comparisons certifying a loss of at least one ordinary observer on each assignment passing the binary observer, there is a permutation of the bundles with unit-step paths in those comparisons from every lower bound to the corresponding upper bound. Each path stays in one row. A certified loss uses the same rival for the unmodified comparison and every possible single deletion.
-/

namespace EfSpread
open EfVacant Finset
variable {m : ℕ}

/-- Only allocations satisfying the binary observer need be tested. -/
def Need (u : Bag m → Fin 2) (S : Bag m) (A : Fin 3 → Bag m) :=
  Available (fun _ _ => 0) S A ∧ ∀ i, Test u S (A i)

/-- The strict comparisons witnessing a loss to the same rival,
including the comparison without deletion. -/
def Loss (r : Bag m → Bag m → Prop) (X Y : Bag m) :=
  r X Y ∧ ∀ g ∈ X ∪ Y, r (X.erase g) (Y.erase g)

def Covers (u : Bag m → Fin 2) (R : Fin 3 → Bag m → Bag m → Prop) :=
  ∀ S A, Need u S A → ∃ i, Loss (R i) (A i) S ∨ ∃ j, Loss (R i) (A i) (A j)

def Defeat (u : Bag m → Fin 2) (v : TripleProfile m) :=
  ¬ ∃ S A, Available v S A ∧ ∀ i, Test u S (A i)

def realScores (v : Fin 3 → Bag m → ℕ) : TripleProfile m := fun i X => (v i X : ℝ)

variable {u : Bag m → Fin 2}

lemma covers (v : TripleProfile m) :
    Defeat u v ↔ Covers u (fun i x y => v i x < v i y) := by
  have eq (i : Fin 3) (x y : Bag m) :
      Loss (fun X Y => v i X < v i Y) x y ↔ ¬ Test (v i) x y := by
    simp [Loss,Test]
  constructor
  · intro bad S A hyp
    by_contra! hn
    apply bad
    refine ⟨S,A,⟨hyp.1.1,?_,?_⟩,hyp.2⟩
    · intro i
      exact of_not_not (fun no => (hn i).1 ((eq _ _ _).mpr no))
    · intro i j
      exact of_not_not (fun no => (hn i).2 j ((eq _ _ _).mpr no))
  · rintro h ⟨S,A,ok,last⟩
    obtain ⟨i,hl|⟨j,hl⟩⟩ := h S A
      ⟨⟨ok.1,fun _ => .inl le_rfl,fun _ _ => .inl le_rfl⟩,last⟩
    · exact (eq _ _ _).mp hl (ok.2.1 i)
    · exact (eq _ _ _).mp hl (ok.2.2 i j)

lemma suffices_cover {R : Fin 3 → Bag m → Bag m → Prop}
    (hc : Covers u R) {v : Fin 3 → Bag m → ℕ} (hv : Respects v R) :
    Defeat u (realScores v) := by
  apply (covers _).mpr
  intro S A h
  have go (i : Fin 3) (x y : Bag m) (d : Loss (R i) x y) :
      Loss (fun a b => realScores v i a < realScores v i b) x y := by
    have up (a b) (r : R i a b) : realScores v i a < realScores v i b :=
      Nat.cast_lt.mpr (hv i a b r)
    exact ⟨up _ _ d.1,fun g hg => up _ _ (d.2 g hg)⟩
  obtain ⟨i,hh|⟨j,hh⟩⟩ := hc S A h
  · exact ⟨i,.inl (go _ _ _ hh)⟩
  · exact ⟨i,.inr ⟨j,go _ _ _ hh⟩⟩

lemma nonzero {v : Fin 3 → Bag m → ℕ} {l h : Bag m → ℕ}
    (fit : Bounds v l h) (bad : Defeat u (realScores v)) :
    0 < cost l h := by
  classical
  have le (x) : l x ≤ h x := (fit 0 x).1.trans (fit 0 x).2
  by_contra! small
  have eq (x) : l x = h x := by
    by_contra ne
    have t := sum_lt_sum (s := univ) (f := l) (g := h) (fun a _ => le a)
      ⟨x,mem_univ _,lt_of_le_of_ne (le x) ne⟩
    unfold cost at small
    omega
  have same (i : Fin 3) (x) : realScores v i x = (h x : ℝ) := by
    have t := fit i x
    rw [eq x] at t
    exact congrArg Nat.cast (le_antisymm t.2 t.1)
  have good := ef1_four_vacancy_envelope (d := 0) (realScores v) (fun x => h x)
    (fun i x => (same i x).le)
    (by
      intro i A S _ ex
      have : S = ∅ := eq_empty_iff_forall_notMem.mpr (by
        intro j hj
        obtain ⟨z,_,hz⟩ := ex j hj
        exact (same i z).not_lt hz)
      simp [this])
    (fun _ => ⟨∅,by simp,by simp⟩)
  exact bad (((ef1_four_vacancy_layers _).2.mpr good) u)

end EfSpread

open EfSpread EfVacant Finset in
theorem ef1_four_spread_paths {m : ℕ} (w : TripleProfile m) (bad : ¬ second w) :
    ∃ (u : Bag m → Fin 2) (v : Fin 3 → Bag m → ℕ) (l h : Bag m → ℕ),
      Defeat u w ∧ Defeat u (realScores v) ∧ Bounds v l h ∧ 0 < cost l h ∧
      (∀ q a b, Defeat u (realScores q) → Bounds q a b → cost l h ≤ cost a b) ∧
      ∀ R, Covers u R → Respects v R → Packing v l h R := by
  classical
  have hu : ∃ u, Defeat u w := by
    by_contra! n
    exact bad ((ef1_four_vacancy_layers w).2.mp (fun u => of_not_not (n u)))
  obtain ⟨u,fail⟩ := hu
  let rank (i : Fin 3) (x : Bag m) := (univ.filter fun y => w i y < w i x).card
  have rankBad : Defeat u (realScores rank) := by
    apply suffices_cover ((covers w).mp fail)
    intro i x y e
    apply card_lt_card
    refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 e⟩,?_⟩
    intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ x,e⟩))).2
  let P (n : ℕ) := ∃ q a b, Defeat u (realScores q) ∧ Bounds q a b ∧ cost a b = n
  have ex : ∃ n, P n := by
    refine ⟨_,rank,fun _ => 0,fun _ => Fintype.card (Bag m),rankBad,?_,rfl⟩
    exact fun i x => ⟨Nat.zero_le _,card_le_univ _⟩
  obtain ⟨v,l,h,bad',fit,eq⟩ := Nat.find_spec ex
  have least (q a b) (d : Defeat u (realScores q)) (f : Bounds q a b) :
      cost l h ≤ cost a b :=
    eq.le.trans (Nat.find_min' ex ⟨q,a,b,d,f,rfl⟩)
  refine ⟨u,v,l,h,fail,bad',fit,nonzero fit bad',least,?_⟩
  intro R hc ok
  exact (ef1_minimum_spread v l h R fit ok).mp fun q a b f valid =>
    least q a b (suffices_cover hc valid) f
