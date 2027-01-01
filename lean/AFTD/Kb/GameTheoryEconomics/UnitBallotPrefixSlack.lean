import AFTD.Prelude
import AFTD.Kb.Tcs.TournamentDegreeVectorRealizable
import AFTD.Kb.Tcs.TournamentCutAddCutComplEqSumOutCount
import AFTD.Kb.Tcs.TournamentCutCountSelfEqChooseTwo
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.DigraphCutCount
import AFTD.Kb.Tcs.DigraphOutCount

/-!
# unit_ballot_prefix_slack

Topic: social_choice   Node: 9f441ea26495

Provenance: helper lemma. OP-3476, Conjecture 1 of arXiv:2612.15764, Section 10. Helper for realizing the tournament scores by three ballots via reversals of the order of indices.

The cumulative sum of outdegree minus zero-based index over each initial segment of a tournament is nonnegative and vanishes over the whole tournament.
-/

theorem unit_ballot_prefix_slack (n : ℕ) (d : Fin n → ℕ)
    (h : tournament_degree_vector_realizable n d) :
    (∀ k : ℕ, 0 ≤ ∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0) ∧
    (∑ i : Fin n, ((d i : ℤ) - i.val)) = 0 := by
  classical
  obtain ⟨T,ht,hd⟩ := h
  let S (k : ℕ) := Finset.univ.filter fun i : Fin n => i.val < k
  have main (k : ℕ) :
      (∑ i : Fin n, if i.val < k then (d i : ℤ) - i.val else 0) =
      (digraph_cut_count T (S k) (S k)ᶜ : ℤ) := by
    have im : (S k).image Fin.val = Finset.range (min n k) := by
      ext x
      simp only [S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
      constructor
      · rintro ⟨i,p,rfl⟩; omega
      · intro p
        exact ⟨⟨x,by omega⟩,by simpa using (show x < k by omega),rfl⟩
    have inj : Set.InjOn (@Fin.val n) ↑(S k) := fun _ _ _ _ h => Fin.ext h
    have small : ∑ i ∈ S k, i.val = Nat.choose (S k).card 2 := by
      have ha := Finset.card_image_of_injOn inj
      rw [im,Finset.card_range] at ha
      rw [← Finset.sum_image (f:=fun x : ℕ => x) (g:=Fin.val) inj,im,ha,Finset.sum_range_id,Nat.choose_two_right]
    have g := tournament_cut_add_cut_compl_eq_sum_out_count n T (S k)
    rw [tournament_cut_count_self_eq_choose_two n T ht,← small] at g
    simp only [hd] at g
    rw [← Finset.sum_filter, Finset.sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum]
    change ((↑(∑ i ∈ S k, d i) : ℤ) - ↑(∑ i ∈ S k, i.val)) = _
    omega
  constructor
  · intro k; rw [main]; omega
  · have eq := main n
    have he : S n = Finset.univ := by ext i; simp [S]
    simpa [he,digraph_cut_count] using eq
