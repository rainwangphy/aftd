import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# balanced_chain_block_motion

Topic: combinatorics   Node: 1c34d8b46a7c

Provenance: helper lemma. Step toward balanced_chain_quadratic, OP-4444, the size gap in §7 of arXiv:2612.39219. Part of the construction of the probability measure in balanced_chain_eight_rank_law.

Let n,s be positive, h≤8, and 2m_j sum to n over h+1 indices with 2m_j≥n/s. On each site of a set B_j the indicators of A_k equal one exactly for k≥j. Suppose R_k differs from A_k at at most 2n/(10^9 s) sites. Let w_k be zero or have magnitude at least 2s/n, with either some w_k nonzero or |c|≥8/n. Suppose p−q−c equals the sum of w_k over R_k containing the site except at most 2n/(10^9 s) times, and never exceeds that sum in absolute magnitude. Then some j and a with 4m_j a≥1 satisfy |p−q|≤32a everywhere, and one of p−q and q−p is at least a throughout B_j except on at most m_j/100000 sites.
-/

open Finset in
set_option maxHeartbeats 1600000 in
theorem balanced_chain_suffix_shift {n s h : ℕ} (np : 0 < n) (hh : h ≤ 8)
    (m : Fin (h+1) → ℕ) (total : ∑ j, 2*m j = n) (low : ∀ j, n ≤ s*(2*m j))
    (c : ℝ) (w : Fin h → ℝ)
    (jump : ∀ k, w k ≠ 0 → (2:ℝ)*s ≤ n*|w k|)
    (ne : (8:ℝ) ≤ n*|c| ∨ ∃ k, w k ≠ 0) :
    ∃ j : Fin (h+1), ∃ a : ℝ, 1 ≤ (4:ℝ)*m j*a ∧ |c| ≤ a ∧
      (∀ k, |w k| ≤ 2*a) ∧ |c + ∑ k : Fin h, if j.val ≤ k.val then w k else 0| = a := by
  classical
  let D (j : Fin (h+1)) := c + ∑ k : Fin h, if j.val ≤ k.val then w k else 0
  have last : D (Fin.last h) = c := by
    have hn (k : Fin h) : ¬ h ≤ k.val := not_le.mpr k.isLt
    simp [D,hn]
  by_cases e : ∀ k, w k = 0
  · obtain ⟨j,_,top⟩ := exists_max_image univ m univ_nonempty
    have big : n ≤ 9*(2*m j) := by
      calc
        n = ∑ i, 2*m i := total.symm
        _ ≤ ∑ _i : Fin (h+1), 2*m j := sum_le_sum fun i hi => Nat.mul_le_mul_left 2 (top _ hi)
        _ = (h+1)*(2*m j) := by simp
        _ ≤ 9*(2*m j) := Nat.mul_le_mul_right _ (by omega)
    have jumpc := ne.resolve_right (by push Not; exact e)
    refine ⟨j,|c|,?_,le_rfl,fun k => by rw [e k,abs_zero]; positivity,by simp [e]⟩
    have bn : (n:ℝ) ≤ 9*(2*m j) := by exact_mod_cast big
    nlinarith [mul_le_mul_of_nonneg_right bn (abs_nonneg c)]
  push Not at e
  obtain ⟨k,hk⟩ := e
  obtain ⟨j,_,top⟩ := exists_max_image univ (fun i => |D i|) univ_nonempty
  have bd (i : Fin (h+1)) : |D i| ≤ |D j| := top i (mem_univ _)
  have each (i : Fin h) : |w i| ≤ 2*|D j| := by
    have diff : D i.castSucc - D i.succ = w i := by
      dsimp only [D,Fin.val_castSucc,Fin.val_succ]
      rw [add_sub_add_left_eq_sub,← sum_sub_distrib,sum_eq_single i]
      · simp
      · intro l _ hli
        have : l.val ≠ i.val := fun h => hli (Fin.ext h)
        by_cases hi : i.val ≤ l.val
        · rw [if_pos hi,if_pos (show i.val+1 ≤ l.val by omega),sub_self]
        · rw [if_neg hi,if_neg (show ¬ i.val+1 ≤ l.val by omega),sub_self]
      · simp
    rw [← diff,two_mul]
    exact (abs_sub _ _).trans (add_le_add (bd _) (bd _))
  refine ⟨j,|D j|,?_,by simpa only [last] using bd (Fin.last h),each,rfl⟩
  have hn : (0:ℝ) < n := by exact_mod_cast np
  have step : (s:ℝ) ≤ n*|D j| := by
    nlinarith [jump k hk,mul_le_mul_of_nonneg_left (each k) hn.le]
  have sm : (n:ℝ) ≤ s*(2*(m j : ℝ)) := by exact_mod_cast low j
  apply le_of_mul_le_mul_left _ hn
  nlinarith [mul_le_mul_of_nonneg_right step (show (0:ℝ) ≤ 2*m j by positivity)]

open Finset in
set_option maxHeartbeats 2200000 in
theorem balanced_chain_block_motion {n s h : ℕ} (np : 0 < n) (sp : 0 < s) (hh : h ≤ 8)
    (B : Fin (h+1) → Finset (Fin n)) (m : Fin (h+1) → ℕ)
    (total : ∑ j, 2*m j = n) (low : ∀ j, n ≤ s*(2*m j))
    (A R : Fin h → Finset (Fin n))
    (rank : ∀ j, ∀ i ∈ B j, ∀ k : Fin h, i ∈ A k ↔ j.val ≤ k.val)
    (close : ∀ k, 1000000000*s*(univ.filter (fun i => ¬ (i ∈ A k ↔ i ∈ R k))).card ≤ 2*n)
    (c : ℝ) (w : Fin h → ℝ)
    (jump : ∀ k, w k ≠ 0 → (2:ℝ)*s ≤ n*|w k|)
    (ne : (8:ℝ) ≤ n*|c| ∨ ∃ k, w k ≠ 0)
    (p q : Fin n → ℝ)
    (bd : ∀ i, |p i - q i - c| ≤ |∑ k, if i ∈ R k then w k else 0|)
    (err : 1000000000*s*(univ.filter (fun i =>
      p i - q i - c ≠ ∑ k, if i ∈ R k then w k else 0)).card ≤ 2*n) :
    ∃ (j : Fin (h+1)) (a : ℝ), 1 ≤ (4 : ℝ)*m j*a ∧
      (∀ i, |p i - q i| ≤ 32*a) ∧
      (100000 * ((B j).filter (fun i => q i - p i < a)).card ≤ m j ∨
       100000 * ((B j).filter (fun i => p i - q i < a)).card ≤ m j) := by
  classical
  obtain ⟨j,a,ha,hc,hw,hs⟩ := balanced_chain_suffix_shift np hh m total low c w jump ne
  have ap := (abs_nonneg _).trans hc
  refine ⟨j,a,ha,?_,?_⟩
  · intro i
    have sm : |∑ k, if i ∈ R k then w k else 0| ≤ 16*a := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _k : Fin h, 2*a := by
          refine sum_le_sum ?_
          intro k _
          split
          · exact hw k
          rw [abs_zero]; positivity
        _ = h*(2*a) := by simp
        _ ≤ 16*a := by
          have he : (h:ℝ) ≤ 8 := by exact_mod_cast hh
          nlinarith
    have e := abs_add_le (p i - q i - c) c
    rw [sub_add_cancel] at e
    linarith [(bd i).trans sm]
  let U (k : Fin h) := univ.filter (fun i => ¬ (i ∈ A k ↔ i ∈ R k))
  let V := univ.filter (fun i => p i - q i - c ≠ ∑ k, if i ∈ R k then w k else 0)
  let bad := V ∪ univ.biUnion U
  have few : 100000*bad.card ≤ m j := by
    have first : 1000000000*s*(univ.biUnion U).card ≤ 16*n := by
      calc
        _ ≤ 1000000000*s*∑ k, (U k).card := Nat.mul_le_mul_left _ card_biUnion_le
        _ = ∑ k, 1000000000*s*(U k).card := mul_sum ..
        _ ≤ ∑ _k : Fin h, 2*n := sum_le_sum fun k _ => close k
        _ = h*(2*n) := by simp
        _ ≤ 8*(2*n) := Nat.mul_le_mul_right _ hh
        _ = _ := by ring
    have second : 1000000000*s*bad.card ≤ 18*n := by
      apply (Nat.mul_le_mul_left (1000000000*s) (card_union_le V (univ.biUnion U))).trans
      rw [Nat.mul_add]
      exact (Nat.add_le_add err first).trans (by omega)
    apply Nat.le_of_mul_le_mul_left _ sp
    nlinarith only [second, low j]
  let b := c + ∑ k : Fin h, if j.val ≤ k.val then w k else 0
  have exactb (i) (hi : i ∈ B j) (ok : i ∉ bad) : p i - q i = b := by
    have hnot : i ∉ V := fun hv => ok (mem_union_left _ hv)
    have hv : p i - q i - c = ∑ k, if i ∈ R k then w k else 0 := by
      by_contra g
      exact hnot (mem_filter.mpr ⟨mem_univ _,g⟩)
    have same (k : Fin h) : i ∈ R k ↔ j.val ≤ k.val := by
      apply Iff.trans _ (rank j i hi k)
      by_contra g
      exact ok (mem_union_right _ (mem_biUnion.mpr
        ⟨k,mem_univ _,mem_filter.mpr ⟨mem_univ _,fun t => g t.symm⟩⟩))
    simp_rw [same] at hv
    dsimp only [b]
    linarith
  change |b| = a at hs
  rcases le_total b 0 with hb|hb
  · left
    apply le_trans _ few
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    by_contra hbad
    rw [abs_of_nonpos hb] at hs
    linarith [exactb i hi hbad]
  right
  apply le_trans _ few
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  by_contra hbad
  rw [abs_of_nonneg hb] at hs
  linarith [exactb i hi hbad]
