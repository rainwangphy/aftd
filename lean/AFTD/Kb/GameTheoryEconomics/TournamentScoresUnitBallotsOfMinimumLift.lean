import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairExcursionInduction
import AFTD.Kb.GameTheoryEconomics.UnitScoreSlackHeights
import AFTD.Kb.GameTheoryEconomics.RankPairSurplusZero
import AFTD.Kb.GameTheoryEconomics.RankPairShortTransfer
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfDistinctRankSums
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_of_minimum_lift

Topic: social_choice   Node: 2f0751fc4e0c

Provenance: original. Related work: OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. For the binary X-ray problem see https://math.mit.edu/~apost/papers/xray.pdf#page=9 and arXiv:2608.01442 Theorem 1.7 (fractional realization). Reduction of the entire problem to rank_pair_surplus_to_minimum.

Suppose for every length at most n the following holds. For a strictly increasing list T with minimum at least two and first gap at least two, if increasing one coordinate by one gives a sum of two rank permutations with a zero at that coordinate, the increase can instead be placed at the minimum. Then for every nondecreasing tournament score vector d of length n there are three ballots with identity first ballot, every comparison split, and Borda totals n−1+d(i).
-/

theorem tournament_scores_unit_ballots_of_minimum_lift (n : ℕ) (d : Fin n → ℕ)
    (hd : Monotone d) (h : tournament_degree_vector_realizable n d)
    (lift : ∀ (m : ℕ), m ≤ n → ∀ T : Fin m → ℕ, StrictMono T →
      ∀ x y : Fin m, y.val = 0 → 2 ≤ T y → (∀ i, i ≠ y → T y + 2 ≤ T i) →
      ∀ A B : Equiv.Perm (Fin m), (A x).val = 0 →
        (∀ i, (A i).val + (B i).val = T i + if i = x then 1 else 0) →
        ∃ C D : Equiv.Perm (Fin m), ∀ i,
          (C i).val + (D i).val = T i + if i = y then 1 else 0) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n), P 0 = Equiv.refl _ ∧
      (∀ i j, i ≠ j → ∃ v, P v i < P v j) ∧
      ∀ i, borda_score 3 n P i = n - 1 + d i := by
  obtain ⟨H,hs,hf,step⟩ := unit_score_slack_heights n d h
  suffices ∃ A B : Equiv.Perm (Fin n), ∀ i, (A i).val + (B i).val + H i.val =
      2*i.val + H (i.val+1) by
    obtain ⟨A,B,s⟩ := this
    exact unit_ballots_of_distinct_rank_sums n d hd A B fun i => by
      have := s i
      have := step i
      omega
  refine rank_pair_excursion_induction n H hs hf ?_
  intro l m k mn len left right mid A B p x y hx hy
  let S (i : Fin m) := (A i).val + (B i).val
  let T (i : Fin m) := S i - if i = x then 1 else 0
  let I (i : Fin m) : Fin n := ⟨l+i.val,by omega⟩
  have inc {i j : Fin m} (hij : i < j) :
      S i + l + (if i = y then 1 else 0) ≤ d (I i) + i.val ∧
      d (I j) + j.val + (if j = x then 1 else 0) ≤ S j + l := by
    have a := step (I i)
    have b := step (I j)
    change d (I i) + H (l+i.val) = l+i.val + H (l+i.val+1) at a
    change d (I j) + H (l+j.val) = l+j.val + H (l+j.val+1) at b
    have s : S i + (H (l+i.val)-(k+1)) = 2*i.val + (H (l+i.val+1)-(k+1)) := p i
    have t : S j + (H (l+j.val)-(k+1)) = 2*j.val + (H (l+j.val+1)-(k+1)) := p j
    have c := mid (l+i.val+1) (by omega) (by omega)
    have f := mid (l+j.val) (by omega) (by omega)
    constructor
    · by_cases iy : i = y
      · rw [if_pos iy]; rw [show l+i.val = l by omega] at a s c; omega
      rw [if_neg iy]; omega
    by_cases jx : j = x
    · rw [if_pos jx]; rw [show l+j.val+1 = l+m by omega] at b t; omega
    rw [if_neg jx]; omega
  have mono {i j : Fin m} (lt : i < j) : T i + 1 + (if i = y then 1 else 0) ≤ T j := by
    have := hd (show I i ≤ I j by change l+i.val ≤ l+j.val; omega)
    obtain ⟨a,b⟩ := inc lt
    unfold T
    split_ifs at * <;> omega
  have strict : StrictMono T := fun _ _ lt => by have := mono lt; omega
  have gap (i) (ne : i ≠ y) : T y + 2 ≤ T i := by
    have a := mono (show y < i by omega)
    rw [if_pos rfl] at a
    omega
  have pos := gap x (by omega)
  have old (i) : (A i).val + (B i).val = T i + if i = x then 1 else 0 := by
    change S i = _
    by_cases ix : i = x
    · subst i; unfold T at pos ⊢; simp only [if_true] at pos ⊢; omega
    simp [T,ix]
  by_cases small : T y ≤ 1
  · exact rank_pair_short_transfer m A B x y (by omega)
      (Or.inl (by have a := old y; rw [if_neg (show y ≠ x by omega)] at a; omega))
  obtain ⟨C,D,z,zero,r⟩ := rank_pair_surplus_zero m T ⟨A,B,x,old⟩
  obtain ⟨E,F,t⟩ := lift m (by omega) T strict z y hy (by omega) gap C D zero r
  exact ⟨E,F,fun i => by have := t i; have := old i; omega⟩
