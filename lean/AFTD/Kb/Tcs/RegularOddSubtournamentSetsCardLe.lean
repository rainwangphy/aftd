import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412BinomialSupportCount
import AFTD.Kb.Tcs.RegularSubtournamentSets
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.Op3412CountViaSupports
import AFTD.Kb.Tcs.TournamentInDegree
import AFTD.Kb.Tcs.Op3412SkewSupportPartition

/-!
# regular_odd_subtournament_sets_card_le

Topic: combinatorics   Node: c118fc49568f

Provenance: helper lemma. step towards odd_carousel_regular_extremum

For any tournament T on Fin n and k ≥ 1, the number of regular m-element subtournaments of T (where m = 2k+1) is at most B(n) = choose(⌊(n+m)/2⌋, m) + choose(⌊(n+m-1)/2⌋, m), via op3412_binomial_support_count applied with constant coloring and the uniform positive kernel vector.
-/

/-- For any tournament T on Fin n and k ≥ 1, the number of regular m-element subtournaments of T (where m = 2k+1) is at most B(n). -/
theorem regular_odd_subtournament_sets_card_le (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
    (T : Digraph (Fin n)) (hT : digraph_is_tournament T) :
    let m := 2 * k + 1
    let B := fun n : ℕ => ((n + m) / 2).choose m + ((n + m - 1) / 2).choose m
    ((regular_subtournament_sets T).filter (fun X => X.card = m)).card ≤ B n := by
  classical
  intro m B
  apply op3412_binomial_support_count (m := 2*k+1) (by omega) T hT (fun _ => false)
  intro X hX
  obtain ⟨hmem,hx⟩ := Finset.mem_filter.mp hX
  simp only [regular_subtournament_sets, Finset.mem_filter] at hmem
  have hr := hmem.2.2
  refine ⟨hx,false,?_⟩
  have hodd : ¬Even (2*k+1) := by simp
  rw [AltGame.liftS, if_neg hodd]
  refine ⟨fun _ => 1, (Finset.card_pos.mp (by omega : 0 < X.card)).image _, fun _ _ => one_pos, ?_⟩
  intro i hi
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
  rw [Finset.sum_image (fun _ _ _ _ he => Option.some.inj he)]
  have hu (j : Fin n) :
      AltGame.sw T (fun _ => false) false (some v) (some j) * 1 =
       1 - (if j = v then 1 else 0) - 2 * (if T.Adj j v then 1 else 0) := by
    by_cases h : v = j
    · subst j
      simp [AltGame.sw, hT.1 v]
    by_cases a : T.Adj j v <;> norm_num [AltGame.sw, AltGame.swColor, h, Ne.symm h, hT.2 v j h, a]
  simp_rw [hu]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq' _ v, if_pos hv,
    ← Finset.mul_sum, ← Finset.sum_filter]
  have e : 2 * (((X.filter (fun j => T.Adj j v)).card : ℕ) : ℝ) + 1 = X.card := by
    exact_mod_cast (show 2 * (X.filter (fun j => T.Adj j v)).card + 1 = X.card from hr v hv)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith
