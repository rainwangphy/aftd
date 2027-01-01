import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BordaScore
import AFTD.Kb.GameTheoryEconomics.UnitBallotRankOfInjective
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# unit_ballots_of_transfer_keys

Topic: social_choice   Node: e5614fe4b07c

Provenance: helper lemma. OP-3476, Conjecture 1 of arXiv:2612.15764, Section 10. Helper for realizing the tournament scores by three ballots via reversals of the order of indices.

Suppose two injective integer keys lo and hi on candidates give a directed transfer from x to y when lo x exceeds lo y and hi x is less than hi y. Each transfer goes from a lower index to a higher one. If the number sent minus received at each candidate equals its target score minus its index, then three linear ballots with no unanimous pair realize the shifted scores.
-/

theorem unit_ballots_of_transfer_keys (n : ℕ) (d : Fin n → ℕ)
    (lo hi : Fin n → ℤ) (hl : Function.Injective lo) (hh : Function.Injective hi)
    (hord : ∀ x y, lo y < lo x → hi x < hi y → x < y)
    (hscore : ∀ x, (d x : ℤ) - x.val =
      ∑ y : Fin n, ((if lo y < lo x ∧ hi x < hi y then (1 : ℤ) else 0) -
        (if lo x < lo y ∧ hi y < hi x then (1 : ℤ) else 0))) :
    ∃ P : Fin 3 → Equiv.Perm (Fin n),
      (∀ x y : Fin n, x ≠ y → ∃ v : Fin 3, P v x < P v y) ∧
      ∀ x : Fin n, borda_score 3 n P x = n - 1 + d x := by
  obtain ⟨a,ha⟩ := unit_ballot_rank_of_injective n (fun x => -(x.val:ℤ))
    (by intro x y eq; dsimp at eq; omega)
  obtain ⟨b,hb⟩ := unit_ballot_rank_of_injective n (fun x => -lo x)
    (by intro x y eq; exact hl (neg_injective eq))
  obtain ⟨c,hc⟩ := unit_ballot_rank_of_injective n hi hh
  simp only [neg_lt_neg_iff,Nat.cast_lt] at ha hb
  let P : Fin 3 → Equiv.Perm (Fin n) := ![a,b,c]
  refine ⟨P,?_,?_⟩
  · intro x y ne
    by_cases e : y < x
    · exact ⟨0,(ha x y).mpr e⟩
    by_cases f : lo y < lo x
    · exact ⟨1,(hb x y).mpr f⟩
    have le : lo x < lo y := lt_of_le_of_ne (le_of_not_gt f) (hl.ne ne)
    have hlt : hi x < hi y := lt_of_le_of_ne (le_of_not_gt (fun p => e (hord y x le p))) (hh.ne ne)
    exact ⟨2,(hc x y).mpr hlt⟩
  intro x
  have a1 : (Finset.univ.filter fun y : Fin n => a x < a y).card = x.val := by
    rw [show (Finset.univ.filter fun y : Fin n => a x < a y) = Finset.Iio x by
      ext y; simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iio]; exact ha x y]
    exact Fin.card_Iio x
  have rest (y : Fin n) :
      ((if b x < b y then 1 else 0 : ℤ) + (if c x < c y then 1 else 0)) =
       (if x = y then 0 else 1) +
       ((if lo y < lo x ∧ hi x < hi y then 1 else 0) -
        (if lo x < lo y ∧ hi y < hi x then 1 else 0)) := by
    simp only [hb,hc]
    by_cases eq : x = y
    · simp [eq]
    have n₁ := hl.ne eq
    have n₂ := hh.ne eq
    split_ifs <;> omega
  have total := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl (fun y _ => rest y)
  have ct : ∑ y : Fin n, (if x = y then 0 else 1 : ℤ) = (n:ℤ) - 1 := by
    simp_rw [show ∀ y : Fin n, (if x = y then 0 else 1 : ℤ) =
      1 - (if x = y then 1 else 0) by intro y; split <;> simp]
    rw [Finset.sum_sub_distrib]; simp
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib (f:=fun y => if x = y then (0:ℤ) else 1),
      ct,← hscore x] at total
  unfold borda_score
  rw [Fin.sum_univ_three]
  change (Finset.univ.filter fun y => a x < a y).card +
    (Finset.univ.filter fun y => b x < b y).card +
    (Finset.univ.filter fun y => c x < c y).card = _
  rw [a1,Finset.card_filter,Finset.card_filter]
  have z : 0 < n := by omega
  zify [show 1 ≤ n by omega]
  omega
