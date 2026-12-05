import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchPoint

/-!
# hitting_splice_path_pair_switch_bound

Topic: graphs   Node: a005e8f71f03

Provenance: helper lemma. Finite line-coordinate reduction for the rooted pendant-path splice question OP-2995. The graph index is motivated by arXiv:2611.34295, Section 3. Experiment 51874.

For a core with m≤t edges and a splice position a at most half of t, subtract the signed baseline 2m times the sum over depths d=1 through a of d(2d−t) from the total path-pair gain. The resulting switching correction is nonnegative and at most twice the sum for 1≤s<m of (m−s) times floor((t−s+1)^2/4). It attains that upper bound at the midpoint.
-/

open Finset
namespace SpliceLine

theorem truncate_sum (n k : ℕ) (hk : k ≤ n) (f : ℕ → ℚ) :
    (∑ i ∈ range n, if i < k then f i else 0) = ∑ i ∈ range k, f i := by
  rw [← sum_filter]
  have h : (range n).filter (fun i => i < k) = range k := by
    ext i; simp only [mem_filter,mem_range]; omega
  rw [h]

theorem pairs_rect (t : ℕ) (f : ℕ → ℕ → ℚ) :
    pairs t f = ∑ i ∈ range (t+1), ∑ j ∈ range (t+1), if i < j then f i j else 0 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  exact (truncate_sum _ _ (le_of_lt (mem_range.mp hj)) _).symm

theorem sum_id (k : ℕ) :
    (∑ i ∈ range k, (i:ℚ)) = (k:ℚ)*(k-1)/2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,ih]; push_cast; ring

theorem sign_interval (t d i : ℕ) (ht : 2*d ≤ t) (hi : i < d) :
    (∑ j ∈ range (t+1), if d ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) =
       2*((i:ℚ)+1)-((t:ℚ)+1-d) := by
  have ht' : d ≤ t+1 := by omega
  have heq (j : ℕ) : (if d ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) =
      (if t-i ≤ j then 2 else 0) - (if d ≤ j then 1 else 0) := by
    split_ifs <;> (first | (solve | norm_num) | omega)
  simp_rw [heq]
  rw [sum_sub_distrib, ← sum_filter, ← sum_filter]
  have hf (k : ℕ) : (range (t+1)).filter (fun j => k ≤ j) = Ico k (t+1) := by
    ext j; simp only [mem_filter,mem_range,mem_Ico]; tauto
  rw [hf,hf,sum_const,sum_const,Nat.card_Ico,Nat.card_Ico,nsmul_eq_mul,nsmul_eq_mul,
    Nat.cast_sub (by omega : t-i ≤ t+1), Nat.cast_sub (by omega : i ≤ t),Nat.cast_sub ht']
  push_cast
  ring

theorem crossing_sum (t d : ℕ) (ht : 2*d ≤ t) :
    pairs t (fun i j => if i < d ∧ d ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) =
      (d:ℚ)*(2*d-t) := by
  rw [pairs_rect]
  have hrow (i : ℕ) :
      (∑ j ∈ range (t+1), if i < j then (if i < d ∧ d ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) else 0)
      = if i < d then 2*((i:ℚ)+1)-((t:ℚ)+1-d) else 0 := by
    by_cases hi : i < d
    · rw [if_pos hi, ← sign_interval t d i ht hi]
      apply sum_congr rfl; intro j hj
      split_ifs <;> (first | rfl | omega)
    · simp [hi]
  simp_rw [hrow]
  rw [truncate_sum _ _ (by omega : d ≤ t+1)]
  simp only [mul_add,mul_one,sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,sum_id]
  ring

theorem signed_total (t a : ℕ) (ha : 2*a ≤ t) :
    pairs t (signedStep t a) = ∑ l ∈ range a, ((l:ℚ)+1)*(2*((l:ℚ)+1)-t) := by
  induction a with
  | zero => simp [pairs,signedStep]
  | succ a ih =>
    have hmin z : min z (a+1) = min z a + (if a < z then 1 else 0) := by
      split_ifs <;> omega
    have hinc (i j : ℕ) (hij : i < j) : signedStep t (a+1) i j =
        signedStep t a i j + (if i < a+1 ∧ a+1 ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) := by
      simp only [signedStep,hmin,Nat.cast_add]
      split_ifs <;> norm_num <;> first | (solve | ring) | omega
    have he : pairs t (signedStep t (a+1)) = pairs t (signedStep t a) +
        pairs t (fun i j => if i < a+1 ∧ a+1 ≤ j then (if t ≤ i+j then (1:ℚ) else -1) else 0) := by
      simp only [pairs, ← sum_add_distrib]
      apply sum_congr rfl; intro j hj
      apply sum_congr rfl; intro i hi
      exact hinc _ _ (mem_range.mp hi)
    rw [he, ih (by omega), crossing_sum _ _ ha, sum_range_succ]
    push_cast
    ring

theorem diag_sum (t n : ℕ) (hn : n ≤ t) :
    pairs t (fun i j => if i+j=n then ((j:ℚ)-i) else 0) = diagonalWeight n := by
  rw [pairs_rect]
  let k := (n+1)/2
  have hrow (i : ℕ) :
      (∑ j ∈ range (t+1), if i < j then (if i+j=n then ((j:ℚ)-i) else 0) else 0) =
      if i < k then (n:ℚ)-2*i else 0 := by
    by_cases hi : i < k
    · have hik : i < n-i := by dsimp [k] at hi; omega
      have hsum : i+(n-i)=n := by omega
      rw [if_pos hi, sum_eq_single (n-i)]
      · rw [if_pos hik,if_pos hsum,Nat.cast_sub (by omega : i ≤ n)]; ring
      · intro b hb hbn; split_ifs <;> (first | rfl | omega)
      · intro h; exact (h (mem_range.mpr (by omega))).elim
    · rw [if_neg hi]; apply sum_eq_zero; intro j hj
      dsimp [k] at hi
      split_ifs <;> (first | rfl | omega)
  simp_rw [hrow]
  rw [truncate_sum _ _ (by dsimp [k]; omega : k ≤ t+1)]
  simp only [sum_sub_distrib,← mul_sum,sum_id,sum_const,card_range,nsmul_eq_mul]
  change _ = (k:ℚ)*(n+1-k)
  ring

theorem cap_diag (m t i j : ℕ) (hij : i ≤ j) :
    switchCap m t i j =
      ∑ s ∈ range m, if 0 < s ∧ i+j+s=t then 2*((m:ℚ)-s)*((j:ℚ)-i) else 0 := by
  simp only [switchCap,newDiff]
  by_cases hlow : i+j < t
  · rw [if_pos hlow]
    by_cases hclose : t-i-j < m
    · have he : i+j+(t-i-j)=t := by omega
      have hc : 0 ≤ (i:ℚ)+j-t+m := by
        have h : t ≤ i+j+m := by omega
        linarith only [show (t:ℚ) ≤ i+j+m by exact_mod_cast h]
      rw [max_eq_left (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hij)) hc),
        sum_eq_single (t-i-j)]
      · rw [if_pos ⟨by omega,he⟩,Nat.cast_sub (by omega : j ≤ t-i),Nat.cast_sub (by omega : i ≤ t)]
        ring
      · intro s hs hs'; split_ifs <;> (first | rfl | omega)
      · intro hs; exact (hs (mem_range.mpr hclose)).elim
    · have hc : (i:ℚ)+j-t+m ≤ 0 := by
        have h : i+j+m ≤ t := by omega
        linarith only [show (i:ℚ)+j+m ≤ t by exact_mod_cast h]
      rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (by exact_mod_cast hij)) hc),mul_zero]
      symm; apply sum_eq_zero
      intro s hs
      have hs' := mem_range.mp hs
      split_ifs <;> (first | rfl | omega)
  · rw [if_neg hlow]; symm; apply sum_eq_zero; intro s hs
    split_ifs <;> (first | rfl | omega)

theorem cap_total (m t : ℕ) (hm : m ≤ t) : pairs t (switchCap m t) = band m t := by
  unfold pairs
  have he j : (∑ i ∈ range j, switchCap m t i j) =
      ∑ s ∈ range m, ∑ i ∈ range j, if 0 < s ∧ i+j+s=t then 2*((m:ℚ)-s)*((j:ℚ)-i) else 0 := by
    rw [sum_comm]; apply sum_congr rfl; intro i hi
    exact cap_diag m t i j (le_of_lt (mem_range.mp hi))
  simp_rw [he]
  rw [sum_comm]
  unfold band
  rw [mul_sum]
  apply sum_congr rfl
  intro s hs
  by_cases hz : s=0
  · simp [hz]
  · have hst : s ≤ t := le_trans (le_of_lt (mem_range.mp hs)) hm
    have heq i j : (if 0 < s ∧ i+j+s=t then 2*((m:ℚ)-s)*((j:ℚ)-i) else 0) =
        2*((m:ℚ)-s)*(if i+j=t-s then ((j:ℚ)-i) else 0) := by
      split_ifs <;> (first | (solve | ring) | omega)
    simp_rw [heq, ← mul_sum]
    rw [if_neg hz,← diag_sum t (t-s) (Nat.sub_le ..)]
    unfold pairs; ring
end SpliceLine

open Finset SpliceLine

theorem hitting_splice_path_pair_switch_bound (m t a : ℕ) (ha : 2*a ≤ t) (hm : m ≤ t) :
    let E := hitting_splice_path_pair_gain m t a - SpliceLine.baseline m t a
    0 ≤ E ∧ E ≤ SpliceLine.band m t ∧ (2*a=t → E=SpliceLine.band m t) := by
  let gain := fun i j => |coord m t 0 j-coord m t 0 i|-|coord m t a j-coord m t a i|
  let err := fun i j => gain i j - 2*(m:ℚ)*signedStep t a i j
  have he : hitting_splice_path_pair_gain m t a - baseline m t a = pairs t err := by
    unfold baseline
    rw [← signed_total t a ha]
    change pairs t gain - 2*(m:ℚ)*pairs t (signedStep t a) = pairs t err
    simp only [pairs,mul_sum,← sum_sub_distrib,err]
  change 0 ≤ hitting_splice_path_pair_gain m t a - _ ∧ _
  rw [he,← cap_total m t hm]
  refine ⟨sum_nonneg (fun j hj => sum_nonneg (fun i hi => ?_)), ?_, ?_⟩
  · exact (hitting_splice_path_pair_switch_point m t a i j ha (le_of_lt (mem_range.mp hi))).1
  · apply sum_le_sum; intro j hj; apply sum_le_sum; intro i hi
    exact (hitting_splice_path_pair_switch_point m t a i j ha (le_of_lt (mem_range.mp hi))).2.1
  · intro hb; apply sum_congr rfl; intro j hj; apply sum_congr rfl; intro i hi
    exact (hitting_splice_path_pair_switch_point m t a i j ha (le_of_lt (mem_range.mp hi))).2.2 hb
