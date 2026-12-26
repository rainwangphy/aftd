import AFTD.Prelude
import AFTD.Kb.Tcs.MultislopeOfflineCostPos
import AFTD.Kb.Tcs.MultislopeHorizonObstruction
import AFTD.Kb.Tcs.MultislopeMenu
import AFTD.Kb.Tcs.MultislopeScheduleCost
import AFTD.Kb.Tcs.MultislopeOfflineCost

/-!
# multislope_deadline_transfer

Topic: online_algorithms   Node: cbf4f5da4c8a

Provenance: helper lemma. Helper for randomized_multislope_ski_rental_cubic_gap (OP-3625), arXiv:2612.13287 §7. The rate also appears in https://research.luminaryoddities.org/LO-2026-0497/v/1. This proof follows the AFTD OP-3377 technique note of 2026-12-14 and its randomized extension.

Suppose prices d strictly increase and tails w weakly decrease through n, with d(0)=w(n)=A(0)=0 and w(0),A(n)>0. For i<j≤n assume A(j)−A(i)≤w(i)d(j). If ε>0 and R(1+ε) times the sum of w(i)(d(i+1)−d(i)) over i<n is less than A(n), some rates on d give a multislope menu with a finite horizon obstruction at R.
-/

namespace SkiDeadline

open Finset

noncomputable def entry (n i : ℕ) (t : ℕ → ℝ) (T : ℝ) :=
  (insert T (((Icc (i+1) n).filter (fun j => 0 ≤ t j)).image t)).min'
    (insert_nonempty _ _)

lemma entry_le (n i : ℕ) (t : ℕ → ℝ) (T : ℝ) : entry n i t T ≤ T :=
  min'_le _ _ (mem_insert_self _ _)

lemma entry_mono {n i : ℕ} {t : ℕ → ℝ} {S T : ℝ} (h : S ≤ T) :
    entry n i t S ≤ entry n i t T := by
  refine le_min' _ _ _ (fun x hx => ?_)
  rcases mem_insert.mp hx with rfl | hx
  · exact (entry_le _ _ _ _).trans h
  exact min'_le _ _ (mem_insert_of_mem hx)

lemma entry_zero (n i : ℕ) (t : ℕ → ℝ) : entry n i t 0 = 0 := by
  refine le_antisymm (entry_le _ _ _ _) (le_min' _ _ _ (fun x hx => ?_))
  rcases mem_insert.mp hx with rfl | hx
  · exact le_rfl
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hj).2

noncomputable def paid (b t : ℕ → ℝ) (T : ℝ) (j : ℕ) : ℝ :=
  if 0 ≤ t j ∧ t j ≤ T then b j else 0

noncomputable def best (n i : ℕ) (t : ℕ → ℝ) (T : ℝ) : ℕ :=
  (insert i ((Icc 1 n).filter (fun j => 0 ≤ t j ∧ t j ≤ T))).max'
    (insert_nonempty _ _)

lemma best_bounds {n i : ℕ} (hi : i ≤ n) (t : ℕ → ℝ) (T : ℝ) :
    i ≤ best n i t T ∧ best n i t T ≤ n := by
  refine ⟨le_max' _ _ (mem_insert_self _ _), max'_le _ _ _ (fun j hj => ?_)⟩
  rcases mem_insert.mp hj with rfl | hj
  · exact hi
  exact (mem_Icc.mp (mem_filter.mp hj).1).2

lemma best_step {n i : ℕ} {t : ℕ → ℝ} {S T : ℝ} (h : S ≤ T) :
    best n i t S ≤ best n (i+1) t T := by
  refine max'_le _ _ _ (fun j hj => ?_)
  rcases mem_insert.mp hj with rfl | hj
  · exact (Nat.le_succ _).trans (le_max' _ _ (mem_insert_self _ _))
  obtain ⟨hj, h0, ht⟩ := mem_filter.mp hj
  exact le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hj, h0, ht.trans h⟩))

lemma best_paid {n i j : ℕ} {t : ℕ → ℝ} {T : ℝ} (hj : j ∈ Icc 1 n)
    (ht : 0 ≤ t j ∧ t j ≤ T) : j ≤ best n i t T :=
  le_max' _ _ (mem_insert_of_mem (mem_filter.mpr ⟨hj, ht⟩))

lemma price_pos {n : ℕ} {b l : ℕ → ℝ} (hm : multislope_menu n b l)
    {j : ℕ} (hj : j ∈ Icc 1 n) : 0 < b j :=
  hm.1 ▸ (hm.2.2.2 0 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1

lemma initial {n : ℕ} {b l : ℕ → ℝ} (hm : multislope_menu n b l) (t : ℕ → ℝ) :
    b (best n 0 t 0) ≤ multislope_schedule_cost n b l t 0 := by
  change _ ≤ (∑ j ∈ Icc 1 n, paid b t 0 j) + l n * 0 +
    ∑ i ∈ range n, (l i - l (i+1)) * entry n i t 0
  simp only [entry_zero, mul_zero, sum_const_zero, add_zero]
  have hp : ∀ j ∈ Icc 1 n, 0 ≤ paid b t 0 j := by
    intro j hj
    unfold paid
    split
    · exact (price_pos hm hj).le
    · exact le_rfl
  generalize he : best n 0 t 0 = a
  have ha : a ∈ insert 0 ((Icc 1 n).filter (fun j => 0 ≤ t j ∧ t j ≤ 0)) := by
    rw [← he]
    exact max'_mem _ _
  rcases mem_insert.mp ha with rfl | ha
  · rw [hm.1]
    exact sum_nonneg hp
  obtain ⟨hj, ht⟩ := mem_filter.mp ha
  simpa [paid, ht] using single_le_sum hp hj

lemma step {n i : ℕ} {b l t : ℕ → ℝ} {S T : ℝ}
    (hm : multislope_menu n b l) (hi : i < n) (h : S ≤ T)
    (hd : b (i+1) ≤ (l i - l (i+1)) * (T-S)) :
    (if best n i t S < best n (i+1) t T then b (best n (i+1) t T) else 0) ≤
      multislope_schedule_cost n b l t T - multislope_schedule_cost n b l t S := by
  let P := fun j => paid b t T j - paid b t S j
  let L := fun j => (l j - l (j+1)) * (entry n j t T - entry n j t S)
  have hp : ∀ j ∈ Icc 1 n, 0 ≤ P j := by
    intro j hj
    have := price_pos hm hj
    simp only [P, paid, sub_nonneg]
    split_ifs <;> first | exact le_rfl | linarith | grind
  have hl : ∀ j ∈ range n, 0 ≤ L j := by
    intro j hj
    exact mul_nonneg (sub_nonneg.mpr (hm.2.2.2 _ _ (Nat.lt_succ_self j)
      (mem_range.mp hj)).2.le) (sub_nonneg.mpr (entry_mono h))
  have hs : (∑ j ∈ Icc 1 n, P j) + (∑ j ∈ range n, L j) ≤
      multislope_schedule_cost n b l t T - multislope_schedule_cost n b l t S := by
    change _ ≤ ((∑ j ∈ Icc 1 n, paid b t T j) + l n * T +
      ∑ j ∈ range n, (l j - l (j+1)) * entry n j t T) -
      ((∑ j ∈ Icc 1 n, paid b t S j) + l n * S +
      ∑ j ∈ range n, (l j - l (j+1)) * entry n j t S)
    simp only [P, L, mul_sub, sum_sub_distrib]
    linarith only [mul_le_mul_of_nonneg_left h hm.2.2.1]
  refine le_trans ?_ hs
  split_ifs with hlt
  · generalize he : best n (i+1) t T = a at *
    have ha : a ∈ insert (i+1) ((Icc 1 n).filter (fun j => 0 ≤ t j ∧ t j ≤ T)) := by
      rw [← he]
      exact max'_mem _ _
    by_cases hit : 0 ≤ t a ∧ t a ≤ T
    · have hj : a ∈ Icc 1 n := by
        rcases mem_insert.mp ha with rfl | ha
        · exact mem_Icc.mpr ⟨by omega, hi⟩
        exact (mem_filter.mp ha).1
      have hno : ¬ (0 ≤ t a ∧ t a ≤ S) := fun hs' =>
        (not_le.mpr hlt) (best_paid hj hs')
      have hu := single_le_sum hp hj
      simp only [P, paid, if_pos hit, if_neg hno, sub_zero] at hu
      exact hu.trans (le_add_of_nonneg_right (sum_nonneg hl))
    have ha' : a = i+1 := (mem_insert.mp ha).resolve_right fun h' => hit (mem_filter.mp h').2
    rw [ha'] at he hit ⊢
    have heq : entry n i t T = T := by
      refine le_antisymm (entry_le _ _ _ _) (le_min' _ _ _ (fun x hx => ?_))
      rcases mem_insert.mp hx with rfl | hx
      · exact le_rfl
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      obtain ⟨hj, h0⟩ := mem_filter.mp hj
      obtain ⟨hij, hjn⟩ := mem_Icc.mp hj
      by_contra! hlt'
      have hle : j ≤ best n (i+1) t T :=
        best_paid (mem_Icc.mpr ⟨by omega, hjn⟩) ⟨h0, hlt'.le⟩
      have hji : j = i+1 := by omega
      subst j
      exact hit ⟨h0, hlt'.le⟩
    have hli : b (i+1) ≤ L i := by
      unfold L
      rw [heq]
      exact hd.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (entry_le _ _ _ _) _)
        (sub_nonneg.mpr (hm.2.2.2 i (i+1) (Nat.lt_succ_self _) hi).2.le))
    exact (hli.trans (single_le_sum hl (mem_range.mpr hi))).trans
      (le_add_of_nonneg_left (sum_nonneg hp))
  · exact add_nonneg (sum_nonneg hp) (sum_nonneg hl)

lemma ledger (n : ℕ) (w v : ℕ → ℝ) (hw : w n = 0) :
    (∑ i ∈ range n, (w i - w (i+1)) * v (i+1)) =
      w 0 * v 0 + ∑ i ∈ range n, w i * (v (i+1) - v i) := by
  have h := sum_range_sub (fun i => w i * v i) n
  simp only [hw, zero_mul, sum_sub_distrib] at h
  simp only [sub_mul, mul_sub, sum_sub_distrib]
  linarith

lemma weighted {n : ℕ} {b l w A T : ℕ → ℝ} (hm : multislope_menu n b l)
    (hw : w n = 0) (hw' : ∀ i j, i ≤ j → j ≤ n → w j ≤ w i)
    (ha : A 0 = 0) (hA : ∀ i j, i < j → j ≤ n → A j - A i ≤ w i * b j)
    (ht : T 0 = 0) (hT : ∀ i, i < n → T i ≤ T (i+1))
    (hd : ∀ i, i < n → b (i+1) ≤ (l i - l (i+1)) * (T (i+1) - T i))
    (t : ℕ → ℝ) :
    A n ≤ ∑ i ∈ range n, (w i - w (i+1)) * multislope_schedule_cost n b l t (T (i+1)) := by
  let v i := multislope_schedule_cost n b l t (T i)
  let m i := best n i t (T i)
  have wn : ∀ i, i ≤ n → 0 ≤ w i := fun i hi => hw ▸ hw' i n hi le_rfl
  have init : A (m 0) ≤ w 0 * v 0 := by
    have hp : A (m 0) ≤ w 0 * b (m 0) := by
      rcases Nat.eq_zero_or_pos (m 0) with he | he
      · rw [he, ha, hm.1, mul_zero]
      have h := hA 0 _ he (best_bounds (Nat.zero_le n) t (T 0)).2
      rwa [ha, sub_zero] at h
    refine hp.trans (mul_le_mul_of_nonneg_left ?_ (wn 0 (Nat.zero_le n)))
    dsimp [m, v]
    rw [ht]
    exact initial hm t
  have inc : ∀ i ∈ range n, A (m (i+1)) - A (m i) ≤ w i * (v (i+1) - v i) := by
    intro i hi
    have hi' := mem_range.mp hi
    have hms : m i ≤ m (i+1) := best_step (hT i hi')
    have hd' := step (t := t) hm hi' (hT i hi') (hd i hi')
    change (if m i < m (i+1) then b (m (i+1)) else 0) ≤ v (i+1) - v i at hd'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd' (wn _ hi'.le))
    rcases hms.eq_or_lt with he | he
    · rw [he, sub_self, if_neg (lt_irrefl _), mul_zero]
    rw [if_pos he]
    have mb := best_bounds hi'.le t (T i)
    have mb' := (best_bounds hi' t (T (i+1))).2
    have pb := price_pos hm (mem_Icc.mpr (show 1 ≤ m (i+1) ∧ m (i+1) ≤ n from
      ⟨by omega, mb'⟩))
    exact (hA _ _ he mb').trans (mul_le_mul_of_nonneg_right (hw' i _ mb.1 mb.2) pb.le)
  have hh := sum_le_sum inc
  have hmn : m n = n := le_antisymm (best_bounds le_rfl t (T n)).2 (best_bounds le_rfl t (T n)).1
  rw [sum_range_sub (fun i => A (m i)), hmn] at hh
  rw [ledger n w v hw]
  linarith only [init, hh]

lemma deadlines {n : ℕ} {b : ℕ → ℝ} (hb : b 0 = 0)
    (hinc : ∀ i j, i < j → j ≤ n → b i < b j)
    {ε : ℝ} (he : 0 < ε) :
    ∃ l T : ℕ → ℝ, multislope_menu n b l ∧ T 0 = 0 ∧
      ∀ i, i < n → 0 < T (i+1) ∧ T i ≤ T (i+1) ∧
        b (i+1) ≤ (l i - l (i+1)) * (T (i+1) - T i) ∧
        multislope_offline_cost n b l (T (i+1)) ≤ (1+ε) * b (i+1) := by
  let r := min (ε/4) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := min_le_right _ _
  have hre : 4 * r ≤ ε := by linarith [show r ≤ ε/4 from min_le_left _ _]
  let l i := r ^ (i : ℕ)
  let T i := 4 * b i / l (i-1)
  have ht : T 0 = 0 := by simp [T, hb]
  have lp : ∀ i, 0 < l i := fun _ => pow_pos hr _
  refine ⟨l, T, ⟨hb, pow_zero _, (lp n).le, fun i j hij hj =>
    ⟨hinc i j hij hj, pow_lt_pow_right_of_lt_one₀ hr (by linarith) hij⟩⟩, ht, ?_⟩
  intro i hi
  have hb' : 0 < b (i+1) := hb ▸ hinc 0 (i+1) (by omega) hi
  have lt : l (i+1) = l i * r := pow_succ _ _
  have ti : T (i+1) = 4 * b (i+1) / l i := rfl
  have tp : 0 < T (i+1) := by rw [ti]; exact div_pos (by positivity) (lp i)
  have eq : l i * T (i+1) = 4 * b (i+1) := by rw [ti, mul_div_cancel₀ _ (lp i).ne']
  have hs : 2*T i ≤ T (i+1) := by
    cases i with
    | zero => rw [ht]; linarith
    | succ i =>
      have hprev : l i * T (i+1) = 4 * b (i+1) :=
        mul_div_cancel₀ _ (lp i).ne'
      have hprev' : l (i+1) * T (i+1) = 4 * b (i+1) * r := by
        rw [show l (i+1) = l i * r from pow_succ _ _, mul_right_comm, hprev]
      apply le_of_mul_le_mul_left _ (lp (i+1))
      have hbi : 0 < b (i+1) := hb ▸ hinc 0 (i+1) (by omega) hi.le
      linarith only [eq, hprev', mul_le_mul_of_nonneg_left hr' hbi.le,
        hinc (i+1) (i+1+1) (by omega) hi]
  refine ⟨tp, by linarith, ?_, ?_⟩
  · have h₁ : l i / 2 ≤ l i - l (i+1) := by
      rw [lt]
      linarith [mul_le_mul_of_nonneg_left hr' (lp i).le]
    have h₂ : T (i+1)/2 ≤ T (i+1) - T i := by linarith
    have h₃ := mul_le_mul h₁ h₂ (by positivity) ((by positivity : 0 ≤ l i / 2).trans h₁)
    linarith only [eq, h₃]
  refine le_trans (inf'_le (fun j => b j + l j * T (i+1))
    (show i+1 ∈ range (n+1) from mem_range.mpr (by omega))) ?_
  rw [lt, mul_right_comm, eq]
  linarith only [mul_le_mul_of_nonneg_right hre hb'.le]

end SkiDeadline

theorem multislope_deadline_transfer {n : ℕ} {d w A : ℕ → ℝ}
    (hd : d 0 = 0) (hd' : ∀ i j, i < j → j ≤ n → d i < d j)
    (hw : w n = 0) (hw' : ∀ i j, i ≤ j → j ≤ n → w j ≤ w i)
    (hw0 : 0 < w 0) (ha : A 0 = 0)
    (hA : ∀ i j, i < j → j ≤ n → A j - A i ≤ w i * d j)
    (hp : 0 < A n) {ε R : ℝ} (he : 0 < ε)
    (hR : R * (1+ε) * (∑ i ∈ Finset.range n, w i * (d (i+1) - d i)) < A n) :
    ∃ l : ℕ → ℝ, multislope_menu n d l ∧ multislope_horizon_obstruction n d l R := by
  open SkiDeadline Finset in
    obtain ⟨l, T, hm, ht, h⟩ := deadlines hd hd' he
    let q i := w i - w (i+1)
    let v i := multislope_offline_cost n d l (T (i+1))
    have hq : ∀ i ∈ range n, 0 ≤ q i := fun i hi =>
      sub_nonneg.mpr (hw' i (i+1) (Nat.le_succ i) (mem_range.mp hi))
    have hbound : R * (∑ i ∈ range n, q i * v i) < A n := by
      rcases le_total R 0 with hneg | hpos
      · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg hneg (sum_nonneg fun i hi =>
          mul_nonneg (hq i hi) (multislope_offline_cost_pos _ _ _ hm _ (h i (mem_range.mp hi)).1).le)) hp
      have h₀ : (∑ i ∈ range n, q i * d (i+1)) =
          ∑ i ∈ range n, w i * (d (i+1) - d i) := by
        simpa only [hd, mul_zero, zero_add] using ledger n w d hw
      refine lt_of_le_of_lt ?_ hR
      rw [mul_assoc, ← h₀, mul_sum (range n) (fun i => q i * d (i+1))]
      apply mul_le_mul_of_nonneg_left _ hpos
      apply sum_le_sum
      intro i hi
      rw [mul_left_comm (1+ε)]
      exact mul_le_mul_of_nonneg_left (h i (mem_range.mp hi)).2.2.2 (hq i hi)
    refine ⟨l, hm, n, fun i => q i / w 0, fun i => T (i.val+1), ?_, ?_, ?_⟩
    · exact fun i => ⟨div_nonneg (hq i (mem_range.mpr i.isLt)) hw0.le, (h i i.isLt).1⟩
    · rw [Fin.sum_univ_eq_sum_range (fun i => q i / w 0), ← sum_div]
      simp only [q, sum_range_sub', hw, sub_zero, div_self hw0.ne']
    intro t
    let z i := multislope_schedule_cost n d l t (T (i+1))
    have hz : A n ≤ ∑ i ∈ range n, q i * z i :=
      weighted hm hw hw' ha hA ht (fun i hi => (h i hi).2.1) (fun i hi => (h i hi).2.2.1) t
    have avg (u : ℕ → ℝ) :
        (∑ i : Fin n, q i / w 0 * u i) = (∑ i ∈ range n, q i * u i) / w 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => q i / w 0 * u i)]
      simp only [div_mul_eq_mul_div, sum_div]
    rw [avg v, avg z, ← mul_div_assoc]
    exact div_lt_div_of_pos_right (hbound.trans_le hz) hw0
