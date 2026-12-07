import AFTD.Prelude
import AFTD.Kb.Tcs.IdenticalParallelMachinesOpt
import AFTD.Kb.Tcs.WaterFillingLpOpt
import AFTD.Kb.Tcs.KthLargest

/-!
# water_filling_four_machine_six_job_gap

Topic: approximation   Node: f7d0bea962e4

Provenance: original. Related work: OP-2336, arXiv:2611.30731 Section 3 establishes a lower bound of 9/8 using two machines.

On four identical machines with six unit-weight jobs, the first four of length 2, the fifth of length 5 and the sixth of length 7, the optimal total completion time equals 24 and the optimal water-filling LP value equals 2236/105.
-/

open Finset
private theorem four_machine_kth_cast {n : ℕ} (x : Fin n → ℚ) (i : ℕ) :
    kth_largest (fun j => (x j : ℝ)) i =
        (((List.ofFn x).mergeSort (· ≥ ·)).getD i 0 : ℚ) := by
  have h : ((List.ofFn x).mergeSort (· ≥ ·)).map (fun q : ℚ => (q : ℝ)) =
      ((List.ofFn x).map (fun q : ℚ => (q : ℝ))).mergeSort (· ≥ ·) := by
    apply List.map_mergeSort
    intro a _ b _
    simp
  unfold kth_largest
  rw [List.map_ofFn] at h
  change ((List.ofFn ((fun q : ℚ => (q : ℝ)) ∘ x)).mergeSort _).getD i 0 = _
  rw [← h]
  simpa using (List.getD_map ((List.ofFn x).mergeSort (· ≥ ·)) (0 : ℚ) (n := i)
      (fun q : ℚ => (q : ℝ)))

private def four_machine_length (j : Fin 6) : ℚ :=
  if j.val < 4 then 2 else if j.val = 4 then 5 else 7

private def four_machine_completion (j : Fin 6) : ℚ :=
  if j.val < 4 then 2 else if j.val = 4 then 5 + 8/15 else 7 + 16/21

private def four_machine_load (S : Finset (Fin 6)) (i : Fin 4) : ℚ :=
  let b := (S.filter (fun j => 4 ≤ j.val)).card
  let a := (S.filter (fun j => j.val < 4)).card
  let level : ℚ := if 4 < a+b then 2*a/(4-b : ℚ) else 0
  max level (((List.ofFn (fun j => if j ∈ S then four_machine_length j else 0)).mergeSort
    (· ≥ ·)).getD i.val 0)

private theorem four_machine_rational_certificate : ∀ S : Finset (Fin 6),
    (∑ i, four_machine_load S i = ∑ j ∈ S, four_machine_length j) ∧
    (∀ i : Fin 4, ((List.ofFn (fun j => if j ∈ S then four_machine_length j else 0)).mergeSort
        (· ≥ ·)).getD i.val 0 ≤ four_machine_load S i) ∧
    (1/2 : ℚ)*(∑ j ∈ S, (four_machine_length j)^2) + (1/2 : ℚ)*(∑ i, (four_machine_load S i)^2)
      ≤ ∑ j ∈ S, four_machine_length j * four_machine_completion j := by
  unfold four_machine_load four_machine_length four_machine_completion
  simp only [List.mergeSort_eq_insertionSort (· ≥ ·)]
  decide +kernel

private theorem four_machine_mask (S : Finset (Fin 6)) :
    (fun j => (↑(if j ∈ S then four_machine_length j else 0) : ℝ)) =
    (fun j => if j ∈ S then (four_machine_length j : ℝ) else 0) := by
  funext j
  by_cases h : j ∈ S <;> simp [h]

private theorem four_machine_lp_feasible : ∀ S : Finset (Fin 6),
    (1/2:ℝ)*(∑ j ∈ S, (four_machine_length j : ℝ)^2) +
       (1/2:ℝ)*sInf {s : ℝ | ∃ L : Fin 4 → ℝ,
         (∑ i, L i = ∑ j ∈ S, (four_machine_length j : ℝ)) ∧
         (∀ i : Fin 4, kth_largest (fun j => if j ∈ S then (four_machine_length j : ℝ) else 0) i.val ≤ L i) ∧
         s = ∑ i, (L i)^2} ≤ ∑ j ∈ S, (four_machine_length j : ℝ) * (four_machine_completion j : ℝ) := by
  intro S
  obtain ⟨hm, hk, hq⟩ := four_machine_rational_certificate S
  have hL : sInf {s : ℝ | ∃ L : Fin 4 → ℝ,
        (∑ i, L i = ∑ j ∈ S, (four_machine_length j : ℝ)) ∧
        (∀ i : Fin 4, kth_largest
          (fun j => if j ∈ S then (four_machine_length j : ℝ) else 0) i.val ≤ L i) ∧
        s = ∑ i, (L i)^2} ≤ ∑ i, (four_machine_load S i : ℝ)^2 := by
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro _ ⟨L, _, _, rfl⟩
      positivity
    · refine ⟨fun i => (four_machine_load S i : ℝ), ?_, ?_, rfl⟩
      · simpa only [Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) hm
      · intro i
        have hh := four_machine_kth_cast (fun j => if j ∈ S then four_machine_length j else 0) i.val
        rw [four_machine_mask] at hh
        rw [hh]
        exact (Rat.cast_le (K := ℝ)).2 (hk i)
  have hreal : (1/2:ℝ)*(∑ j ∈ S, (four_machine_length j : ℝ)^2) +
      (1/2:ℝ)*(∑ i, (four_machine_load S i : ℝ)^2) ≤ ∑ j ∈ S, (four_machine_length j : ℝ)*(four_machine_completion j : ℝ) := by
    have lifted := (Rat.cast_le (K := ℝ)).2 hq
    push_cast at lifted
    exact lifted
  linarith

private theorem four_machine_lp_upper :
    water_filling_lp_opt 4 6 (fun j => (four_machine_length j : ℝ)) (fun _ => 1) ≤ 2236/105 := by
  unfold water_filling_lp_opt
  apply le_trans _ (show (∑ j : Fin 6, (1:ℝ) * (four_machine_completion j : ℝ)) ≤ 2236/105 by
    simp only [one_mul]
    rw [← Rat.cast_sum, show (∑ j : Fin 6, four_machine_completion j) = 2236/105 by decide +kernel]
    norm_num)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro cost ⟨C, hC, rfl⟩
    apply sum_nonneg
    intro j _
    have hj := hC {j}
    simp only [sum_singleton] at hj
    have h0 : (0:ℝ) ≤ sInf _ := Real.sInf_nonneg (s := {s : ℝ | ∃ L : Fin 4 → ℝ,
        (∑ i, L i = (four_machine_length j : ℝ)) ∧
        (∀ i : Fin 4, kth_largest
          (fun k => if k ∈ ({j} : Finset (Fin 6)) then (four_machine_length k : ℝ) else 0) i.val ≤ L i) ∧
        s = ∑ i, (L i)^2}) (by rintro _ ⟨L, _, _, rfl⟩; positivity)
    have hp : (0 : ℝ) < four_machine_length j := by
      exact_mod_cast (show (0 : ℚ) < four_machine_length j from (by fin_cases j <;> decide))
    rw [one_mul]
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg hp hn
    nlinarith [sq_nonneg (four_machine_length j : ℝ)]
  · exact ⟨_, four_machine_lp_feasible, rfl⟩

private theorem four_machine_start_sum (M : Fin 6 → Fin 4) (s : Fin 6 → ℝ)
    (hs : ∀ j, 0 ≤ s j)
    (hd : ∀ j k, j ≠ k → M j = M k →
      s j + (four_machine_length j : ℝ) ≤ s k ∨ s k + (four_machine_length k : ℝ) ≤ s j) :
    4 ≤ ∑ j, s j := by
  classical
  have hp (j : Fin 6) : (2 : ℝ) ≤ four_machine_length j := by
    exact_mod_cast (show (2 : ℚ) ≤ four_machine_length j from (by fin_cases j <;> decide))
  let small := univ.filter (fun j => s j < 2)
  let large := univ.filter (fun j => ¬ s j < 2)
  have hcard : small.card ≤ 4 := by
    change small.card ≤ Fintype.card (Fin 4)
    apply card_le_card_of_injOn M (t := univ) (fun _ _ => mem_univ _)
    intro j hj k hk heq
    by_contra hne
    have hj' := (mem_filter.mp hj).2
    have hk' := (mem_filter.mp hk).2
    rcases hd j k hne heq with h | h
    · linarith [hs j, hp j]
    · linarith [hs k, hp k]
  have htotal : small.card + large.card = 6 := by
    simpa [small, large] using card_filter_add_card_filter_not (s := (univ : Finset (Fin 6))) (p := fun j => s j < 2)
  have hlarge : 2 ≤ large.card := by omega
  calc
    (4 : ℝ) ≤ (large.card : ℝ)*2 := by exact_mod_cast (show 4 ≤ large.card*2 by omega)
    _ = ∑ _j ∈ large, (2:ℝ) := by simp
    _ ≤ ∑ j ∈ large, s j := sum_le_sum (fun j hj => le_of_not_gt (mem_filter.mp hj).2)
    _ ≤ ∑ j, s j := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => hs j)

private theorem four_machine_schedule_lower :
    24 ≤ identical_parallel_machines_opt 4 6 (fun j => (four_machine_length j : ℝ)) (fun _ => 1) := by
  unfold identical_parallel_machines_opt
  apply le_csInf
  · let M (j : Fin 6) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    let S (j : Fin 6) : ℝ := if j.val < 4 then 0 else 2
    refine ⟨_, M, S, ?_, ?_, rfl⟩
    · intro j
      dsimp [S]
      split <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num [M,S,four_machine_length, Fin.ext_iff]
  · rintro cost ⟨M, S, hs, hd, rfl⟩
    simp only [one_mul, sum_add_distrib]
    have hsum : (∑ j : Fin 6, (four_machine_length j : ℝ)) = 20 := by
      exact_mod_cast (show (∑ j : Fin 6, four_machine_length j) = 20 by decide +kernel)
    linarith [four_machine_start_sum M S hs hd]

private theorem four_machine_level_minimizes {m n : ℕ} {S : Finset (Fin n)} {p C : Fin n → ℝ}
    (h : (1/2:ℝ)*(∑ j ∈ S, (p j)^2) +
       (1/2:ℝ)*sInf {s : ℝ | ∃ L : Fin m → ℝ,
         (∑ i, L i = ∑ j ∈ S, p j) ∧
         (∀ i : Fin m, kth_largest (fun j => if j ∈ S then p j else 0) i.val ≤ L i) ∧
         s = ∑ i, (L i)^2} ≤ ∑ j ∈ S, p j * C j)
    (l : Fin m → ℝ) (hl : ∑ i, l i = ∑ j ∈ S, p j)
    (hk : ∀ i : Fin m, kth_largest (fun j => if j ∈ S then p j else 0) i.val ≤ l i)
    (v : ℝ) (ht : ∀ i : Fin m, l i = v ∨
      (v ≤ l i ∧ l i = kth_largest (fun j => if j ∈ S then p j else 0) i.val)) :
    (1/2:ℝ)*(∑ j ∈ S, (p j)^2) + (1/2:ℝ)*(∑ i, (l i)^2) ≤ ∑ j ∈ S, p j * C j := by
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 1/2))) h
  apply le_csInf
  · exact ⟨_, l, hl, hk, rfl⟩
  rintro _ ⟨L, hL, hK, rfl⟩
  have step (i : Fin m) : (l i)^2 + 2*v*(L i-l i) ≤ (L i)^2 := by
    rcases ht i with e | ⟨hb, e⟩
    · rw [e]
      nlinarith [sq_nonneg (L i-v)]
    · have hh : l i ≤ L i := e ▸ hK i
      nlinarith [sq_nonneg (L i-l i), mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hh)]
  have got := sum_le_sum (s := univ) (fun i _ => step i)
  rwa [sum_add_distrib, ← mul_sum, sum_sub_distrib, hL, hl, sub_self, mul_zero, add_zero] at got

private theorem four_machine_prefix_bound {C : Fin 6 → ℝ} (v f : ℚ)
    (S : Finset (Fin 6))
    (h : (1/2:ℝ)*(∑ j ∈ S, (four_machine_length j : ℝ)^2) +
       (1/2:ℝ)*sInf {s : ℝ | ∃ L : Fin 4 → ℝ,
         (∑ i, L i = ∑ j ∈ S, (four_machine_length j : ℝ)) ∧
         (∀ i : Fin 4, kth_largest (fun j => if j ∈ S then (four_machine_length j : ℝ) else 0) i.val ≤ L i) ∧
         s = ∑ i, (L i)^2} ≤ ∑ j ∈ S, (four_machine_length j : ℝ) * C j)
    (ht : ∀ i : Fin 4, four_machine_load S i = v ∨ (v ≤ four_machine_load S i ∧
      four_machine_load S i = ((List.ofFn (fun j => if j ∈ S then four_machine_length j else 0)).mergeSort
          (· ≥ ·)).getD i.val 0))
    (hf : (1/2:ℚ)*(∑ j ∈ S, (four_machine_length j)^2) + (1/2:ℚ)*(∑ i, (four_machine_load S i)^2) = f) :
    (f : ℝ) ≤ ∑ j ∈ S, (four_machine_length j : ℝ) * C j := by
  obtain ⟨hm,hk,_⟩ := four_machine_rational_certificate S
  have eqk (i : Fin 4) := four_machine_kth_cast (fun j => if j ∈ S then four_machine_length j else 0) i.val
  simp only [four_machine_mask] at eqk
  have lift := congrArg (fun q : ℚ => (q : ℝ)) hf
  push_cast at lift
  rw [← lift]
  refine four_machine_level_minimizes h (fun i => (four_machine_load S i : ℝ)) ?_ ?_ (v : ℝ) ?_
  · simpa only [Rat.cast_sum] using congrArg (fun q : ℚ => (q : ℝ)) hm
  · intro i
    rw [eqk]
    exact (Rat.cast_le (K := ℝ)).2 (hk i)
  · intro i
    rw [eqk]
    rcases ht i with e | ⟨hb,e⟩
    · exact Or.inl (by exact_mod_cast e)
    · exact Or.inr ⟨by exact_mod_cast hb, by exact_mod_cast e⟩

private theorem four_machine_lp_lower :
    (2236/105:ℝ) ≤ water_filling_lp_opt 4 6 (fun j => (four_machine_length j : ℝ)) (fun _ => 1) := by
  unfold water_filling_lp_opt
  apply le_csInf
  · exact ⟨_, _, four_machine_lp_feasible, rfl⟩
  · rintro _ ⟨C, hC, rfl⟩
    let S (k : ℕ) := (univ : Finset (Fin 6)).filter (fun j => j.val < k)
    have h4 := four_machine_prefix_bound 2 16 (S 4) (hC (S 4)) (by
      simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]
      decide +kernel) (by simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]; decide +kernel)
    have h5 := four_machine_prefix_bound (8/3) (131/3) (S 5) (hC (S 5)) (by
      simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]
      decide +kernel) (by simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]; decide +kernel)
    have h6 := four_machine_prefix_bound 4 98 (S 6) (hC (S 6)) (by
      simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]
      decide +kernel) (by simp only [four_machine_load, List.mergeSort_eq_insertionSort (· ≥ ·)]; decide +kernel)
    have ident : (3/10:ℝ)*(∑ j ∈ S 4, (four_machine_length j : ℝ)*C j) +
        (2/35:ℝ)*(∑ j ∈ S 5, (four_machine_length j : ℝ)*C j) +
        (1/7:ℝ)*(∑ j ∈ S 6, (four_machine_length j : ℝ)*C j) = ∑ j, 1*C j := by
      simp only [S, sum_filter, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      fin_cases j <;> norm_num [four_machine_length] <;> ring
    norm_num at h4 h5 h6
    linarith

private theorem four_machine_schedule_upper :
    identical_parallel_machines_opt 4 6 (fun j => (four_machine_length j : ℝ)) (fun _ => 1) ≤ 24 := by
  unfold identical_parallel_machines_opt
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro _ ⟨M,S,hs,_,rfl⟩
    exact sum_nonneg (fun j _ => by have := hs j; have hp : (0:ℝ) ≤ four_machine_length j := by
                                      exact_mod_cast (show (0:ℚ) ≤ four_machine_length j from (by fin_cases j <;> decide))
                                    positivity)
  · let M (j : Fin 6) : Fin 4 := ⟨j.val % 4, Nat.mod_lt _ (by decide)⟩
    let S (j : Fin 6) : ℝ := if j.val < 4 then 0 else 2
    refine ⟨M, S, ?_, ?_, ?_⟩
    · intro j
      dsimp [S]
      split <;> norm_num
    · intro j k
      fin_cases j <;> fin_cases k <;> norm_num [M,S,four_machine_length,Fin.ext_iff]
    · norm_num [Fin.sum_univ_succ, S, four_machine_length, Fin.val_succ]

theorem water_filling_four_machine_six_job_gap :
    let p (j : Fin 6) : ℝ := if j.val < 4 then 2 else if j.val = 4 then 5 else 7
    identical_parallel_machines_opt 4 6 p (fun _ => 1) = 24 ∧
      water_filling_lp_opt 4 6 p (fun _ => 1) = 2236/105 := by
  dsimp only
  have hp : (fun j : Fin 6 => (four_machine_length j : ℝ)) =
        (fun j : Fin 6 => if j.val < 4 then (2:ℝ) else if j.val = 4 then 5 else 7) := by
    funext j
    by_cases h : j.val < 4 <;> by_cases k : j.val = 4 <;> simp [h,k,four_machine_length]
  rw [← hp]
  exact ⟨le_antisymm four_machine_schedule_upper four_machine_schedule_lower, le_antisymm four_machine_lp_upper four_machine_lp_lower⟩
