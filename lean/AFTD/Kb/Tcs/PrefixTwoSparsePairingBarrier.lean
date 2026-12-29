import AFTD.Prelude

/-!
# prefix_two_sparse_pairing_barrier

Topic: combinatorics   Node: ecfd0e1318b6

Provenance: original. Related work: OP-4561, IN-2865, recovered in IN-3175. Local pairing test in the prefix problem of arXiv:2612.08645, section 6. Compare the interval obstruction prefix_two_sparse_matroid_grid.

Let m be a positive natural number and p an involution of the indices 0,…,m²−1. There are a natural number k at most m² and a real signing s of these indices, with each sign equal to 1 or −1 and s(p(t)) = −s(t) whenever p(t) differs from t, for which the sum over all t < k of s(t) times (m + (t mod m))/(4m) is at least m/16.
-/

open Finset
set_option maxHeartbeats 1000000

private theorem pb26_worst {n : ℕ} (p : Fin n → Fin n) (hp : Function.Involutive p)
    (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i, p i ≠ i → s (p i) = -s i) ∧
      (∑ i, if p i = i then w i else |w i - w (p i)|) ≤ 2 * ∑ i, s i * w i := by
  let s (i : Fin n) : ℝ :=
    if w i < w (p i) then -1 else if w (p i) < w i then 1 else if i ≤ p i then 1 else -1
  have flip (i) (h : p i ≠ i) : s (p i) = -s i := by
    dsimp [s]
    rw [hp i]
    split_ifs <;> first | (norm_num; done) | order
  refine ⟨s,fun i => by unfold s; split_ifs <;> simp,flip,?_⟩
  have eq : (∑ i, s (p i) * w (p i)) = ∑ i, s i * w i :=
    Equiv.sum_comp (Function.Involutive.toPerm p hp) (fun i => s i * w i)
  rw [two_mul]
  nth_rw 2 [← eq]
  rw [← sum_add_distrib]
  refine sum_le_sum ?_
  intro i _
  by_cases e : p i = i
  · simp [e,s,hw i]
  rw [if_neg e,flip i e]
  rcases lt_trichotomy (w i) (w (p i)) with h|h|h
  · have t : s i = -1 := if_pos h
    rw [t,abs_of_neg (sub_neg.mpr h)]
    linarith
  · rw [h,sub_self,abs_zero]
    linarith
  · have t : s i = 1 := by simp [s,h,not_lt.mpr h.le]
    rw [t,abs_of_pos (sub_pos.mpr h)]
    linarith

private theorem pb26_span (m x y : ℕ) (xy : x < y) (eq : x%m = y%m) : x + m ≤ y := by
  have l := Nat.mod_add_div x m
  have r := Nat.mod_add_div y m
  have h : x / m < y / m := by
    by_contra! g
    have := Nat.mul_le_mul_left m g
    omega
  have hh := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h)
  rw [Nat.mul_succ] at hh
  omega

private theorem pb26_cost {n : ℕ} (m : ℕ) (hn : n = m * m)
    (i j : Fin n)
    (w : ℕ → Fin n → ℝ)
    (hw : ∀ k t, w k t = if t.val < k then ((m + t.val % m : ℕ) : ℝ) else 0) :
    (n:ℝ) ≤ (n:ℝ) * (if j = i then w n i else |w n i - w n j|) +
      ∑ k ∈ range n, if j = i then w (k+1) i else |w (k+1) i - w (k+1) j| := by
  have pos (k t) : 0 ≤ w k t := by rw [hw]; split <;> positivity
  have cross (x y : Fin n) (h : x.val + m ≤ y.val) :
      (n:ℝ) ≤ ∑ k ∈ range n, |w (k+1) x - w (k+1) y| := by
    have hs : Ico x.val y.val ⊆ range n := by
      intro a ha
      exact mem_range.mpr ((mem_Ico.mp ha).2.trans y.isLt)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
    calc
      (n:ℝ) = (m:ℝ) * m := by exact_mod_cast hn
      _ ≤ ((y.val - x.val : ℕ) : ℝ) * m := by
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show m ≤ y.val - x.val by omega))
          (by positivity)
      _ = ∑ _k ∈ Ico x.val y.val, (m:ℝ) := by simp
      _ ≤ _ := by
        refine sum_le_sum ?_
        intro k hk
        have a := mem_Ico.mp hk
        rw [hw,hw,if_pos (by omega),if_neg (by omega),sub_zero,abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.le_add_right m (x.val % m)
  have z : 0 ≤ ∑ k ∈ range n, if j = i then w (k+1) i else |w (k+1) i - w (k+1) j| :=
    sum_nonneg fun k _ => by split; exact pos _ _; exact abs_nonneg _
  by_cases e : j = i
  · refine le_add_of_le_of_nonneg ?_ ?_
    · rw [if_pos e,hw,if_pos i.isLt]
      apply le_mul_of_one_le_right (by positivity)
      have : 0 < m := by nlinarith [i.isLt]
      exact_mod_cast (show 1 ≤ m + i.val % m by omega)
    · exact z
  by_cases h : i.val % m = j.val % m
  · simp only [if_neg e]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have d : j.val ≠ i.val := fun a => e (Fin.ext a)
    rcases lt_or_gt_of_ne d with l|l
    · simp_rw [abs_sub_comm (w _ i)]
      exact cross j i (pb26_span _ _ _ l h.symm)
    · exact cross i j (pb26_span _ _ _ l h)
  refine le_add_of_le_of_nonneg ?_ z
  rw [if_neg e,hw,hw,if_pos i.isLt,if_pos j.isLt]
  apply le_mul_of_one_le_right (by positivity)
  rw [le_abs]
  rcases lt_or_gt_of_ne h with l|l
  · right
    have p : (↑(m + i.val % m : ℕ) : ℝ) + 1 ≤ ↑(m + j.val % m : ℕ) := by exact_mod_cast (show m + i.val % m + 1 ≤ m + j.val % m by omega)
    linarith
  · left
    have p : (↑(m + j.val % m : ℕ) : ℝ) + 1 ≤ ↑(m + i.val % m : ℕ) := by exact_mod_cast (show m + j.val % m + 1 ≤ m + i.val % m by omega)
    linarith

theorem prefix_two_sparse_pairing_barrier (m : ℕ) (hm : 0 < m)
    (p : Fin (m*m) → Fin (m*m)) (hp : Function.Involutive p) :
    ∃ (k : ℕ) (s : Fin (m*m) → ℝ), k ≤ m*m ∧ (∀ t, s t = 1 ∨ s t = -1) ∧
      (∀ t, p t ≠ t → s (p t) = -s t) ∧
      (m:ℝ) / 16 ≤ ∑ t ∈ Finset.univ.filter (fun t : Fin (m*m) => t.val < k),
        s t * (((m + t.val % m : ℕ) : ℝ) / (4*m)) := by
  classical
  let n := m*m
  have hn : 0 < (n:ℝ) := by unfold n; positivity
  let w (k : ℕ) (i : Fin n) := if i.val < k then ((m + i.val % m : ℕ) : ℝ) else 0
  let c (k : ℕ) (i : Fin n) := if p i = i then w k i else |w k i - w k (p i)|
  let C (k : ℕ) := ∑ i, c k i
  have big : ∃ k ≤ n, (n:ℝ) / 2 ≤ C k := by
    by_contra! h
    have h1 : (n:ℝ) * n ≤ n * C n + ∑ k ∈ range n, C (k+1) := by
      have u := sum_le_sum (s := (univ : Finset (Fin n))) (fun i _ =>
        pb26_cost m (show n = m*m from rfl) i (p i) w (fun _ _ => rfl))
      change (∑ _i : Fin n, (n:ℝ)) ≤ ∑ i : Fin n, ((n:ℝ) * c n i + ∑ k ∈ range n, c (k+1) i) at u
      rw [sum_add_distrib, ← mul_sum,sum_comm (s := univ) (t := range n)] at u
      simpa [C] using u
    have h2 : (∑ k ∈ range n, C (k+1)) ≤ (n:ℝ) * ((n:ℝ) / 2) := by
      simpa using sum_le_sum (s := range n) (fun k hk => (h (k+1) (mem_range.mp hk)).le)
    have h3 := mul_lt_mul_of_pos_left (h n le_rfl) hn
    linarith
  obtain ⟨k,hk,he⟩ := big
  obtain ⟨s,hs,flip,h⟩ := pb26_worst p hp (w k) (fun i => by unfold w; split <;> positivity)
  refine ⟨k,s,hk,hs,flip,?_⟩
  have lo := he.trans h
  have e : (∑ t ∈ univ.filter (fun t : Fin (m*m) => t.val < k),
        s t * (((m + t.val % m : ℕ) : ℝ) / (4*m))) =
      (∑ t : Fin n, s t * w k t) / (4*m) := by
    rw [sum_filter,sum_div]
    apply sum_congr rfl
    intro t _
    dsimp [w]
    split <;> simp [mul_div_assoc]
  rw [e,le_div_iff₀ (by positivity : (0:ℝ) < 4*m)]
  change ((m*m : ℕ) : ℝ) / 2 ≤ 2 * ∑ i, s i * w k i at lo
  rw [Nat.cast_mul] at lo
  linarith
