import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.GameTheoryEconomics.UnitBallotPrefixSlack
import AFTD.Kb.GameTheoryEconomics.UnitBallotsOfTransferKeys
import AFTD.Kb.GameTheoryEconomics.UnitTransferKeysOfDeficitTwo
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphOutCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# tournament_scores_unit_ballots_one_sided

Topic: social_choice   Node: 727f0c661251

Provenance: original. Related work: OP-3476, Section 10, Conjecture 1 of arXiv:2612.15764, https://arxiv.org/pdf/2612.15764#page=17. The paper proves the ranking result and relates fixing the lowest score first to binary X-rays. Here the largest index is first and the other two ballots encode transfers.

Let n be a natural number at least two. Let d be a nondecreasing vector of natural numbers indexed by Fin n that occurs as the outdegrees of a tournament on Fin n. Assume either that every index i satisfies i ≤ d(i) + 2, or that every index i satisfies d(i) ≤ i + 2, with indices starting at zero. Then there are three ballots represented by permutations of Fin n, with smaller ranks preferred. For each ordered pair of distinct candidates x and y some voter prefers x over y, and the total number of candidates ranked below x summed over the three ballots is n minus one plus d(x) for each x.
-/

theorem tournament_scores_unit_ballots_one_sided (n : ℕ) (_hn : 2 ≤ n)
    (d : Fin n → ℕ) (hs : Monotone d) (h : tournament_degree_vector_realizable n d)
    (cap : (∀ i, i.val ≤ d i + 2) ∨ (∀ i, d i ≤ i.val + 2)) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  classical
  obtain ⟨hp,hz⟩ := unit_ballot_prefix_slack n d h
  rcases cap with low|high
  · obtain ⟨p,q,a,b,c,e⟩ := unit_transfer_keys_of_deficit_two n d hs hp hz low
    exact unit_ballots_of_transfer_keys n d p q a b c e
  have bd (i : Fin n) : d i < n := by
    obtain ⟨T,t,hd⟩ := h
    rw [← hd i]
    have b : (Finset.univ.filter fun j => T.Adj i j) ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _,?_⟩
      intro f
      exact t.1 i (Finset.mem_filter.mp (f (Finset.mem_univ i))).2
    simpa [digraph_out_count] using Finset.card_lt_card b
  let e : Fin n → ℕ := fun i => n-1-d i.rev
  have es : Monotone e := by
    intro i j ij
    exact Nat.sub_le_sub_left (hs (Fin.rev_le_rev.mpr ij)) _
  have diff (i : Fin n) : (e i : ℤ) - i.val = -((d i.rev : ℤ) - i.rev.val) := by
    have := bd i.rev
    have e1 : i.rev.val = n-1-i.val := by simp [Fin.val_rev]; omega
    unfold e
    omega
  have small (i : Fin n) : i.val ≤ e i + 2 := by
    have := high i.rev
    have e1 : i.rev.val = n-1-i.val := by simp [Fin.val_rev]; omega
    unfold e
    omega
  have flip (f : Fin n → ℤ) : ∑ i : Fin n, f i.rev = ∑ i, f i := Equiv.sum_comp Fin.revPerm f
  have z : (∑ i : Fin n, ((e i : ℤ) - i.val)) = 0 := by
    simp only [diff,Finset.sum_neg_distrib]
    rw [flip (fun i => (d i : ℤ)-i.val),hz,neg_zero]
  have p (k : ℕ) : 0 ≤ ∑ i : Fin n, if i.val < k then (e i : ℤ) - i.val else 0 := by
    have eq : (∑ i : Fin n, if i.val < k then (e i : ℤ) - i.val else 0) =
        (∑ i : Fin n, if i.val < n-k then (d i : ℤ) - i.val else 0) -
        (∑ i : Fin n, ((d i : ℤ) - i.val)) := by
      rw [← Finset.sum_sub_distrib]
      symm
      rw [← flip (fun i : Fin n => (if i.val < n-k then (d i : ℤ) - i.val else 0) -
        ((d i : ℤ)-i.val))]
      apply Finset.sum_congr rfl
      intro i _
      rw [diff]
      have e1 : i.rev.val = n-1-i.val := by simp [Fin.val_rev]; omega
      split_ifs <;> omega
    rw [eq,hz,sub_zero]
    exact hp _
  obtain ⟨a,b,ia,ib,ord,score⟩ := unit_transfer_keys_of_deficit_two n e es p z small
  refine unit_ballots_of_transfer_keys n d (fun i => b i.rev) (fun i => a i.rev)
    (ib.comp Fin.rev_injective) (ia.comp Fin.rev_injective) ?_ ?_
  · intro x y l u
    exact Fin.rev_lt_rev.mp (ord y.rev x.rev u l)
  intro x
  have sc := score x.rev
  rw [diff,Fin.rev_rev] at sc
  rw [show (d x : ℤ) - x.val = -(-((d x : ℤ)-x.val)) by omega, sc,
    ← Finset.sum_neg_distrib,← flip]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> omega
