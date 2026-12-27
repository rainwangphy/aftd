import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseStarNeighborCuts

/-!
# prefix_two_sparse_dense_rectangles

Topic: combinatorics   Node: 6af261e93725

Provenance: original. Related work: OP-4561, Section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf. Consequence of the star argument in IN-3025 for a full weighted grid. Compare Section 5 of https://arxiv.org/pdf/2202.02217 for the weighted two order problem, and https://arxiv.org/abs/2610.08130 for the different problem of arbitrary point sets.

There exists an absolute nonnegative real C such that for all natural m,d and every array of real numbers w on pairs of natural numbers with entries in [1/2,1] on the first m rows and d columns, there is a real array s on pairs of natural numbers taking values in {−1,1} on those cells such that the absolute sum of s(i,j)w(i,j) over every rectangle of consecutive rows [a,b) and consecutive columns [c,z) within the grid is at most C.
-/

open Finset
set_option maxHeartbeats 900000

private def bfrGraph (d H : ℕ) (i : Fin d) :=
  univ.filter fun j : Fin d =>
    (i.val ≤ j.val ∧ j.val ≤ i.val+H) ∨ d+j.val ≤ i.val+H

private lemma bfrCard {d : ℕ} (T : Finset (Fin d)) (U : Finset ℕ)
    (h : ∀ i ∈ T, i.val ∈ U) : T.card ≤ U.card := by
  exact card_le_card_of_injOn Fin.val (fun i hi => h i hi)
    (fun _ _ _ _ he => Fin.ext he)

private lemma bfrOut {d : ℕ} (H : ℕ) (i : Fin d) :
    (bfrGraph d H i).card ≤ 2*H+1 := by
  let U := Ico i.val (i.val+H+1) ∪ range H
  have hc : (bfrGraph d H i).card ≤ U.card := by
    apply bfrCard
    intro j hj
    have hh := (mem_filter.mp hj).2
    simp only [U,mem_union,mem_range,mem_Ico]
    omega
  refine hc.trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Ico,card_range]; omega

private lemma bfrCross {d : ℕ} (H z : ℕ) (hz : z ≤ d) :
    (∑ i : Fin d, ∑ j ∈ bfrGraph d H i,
      if i.val < z ↔ j.val < z then (0:ℝ) else 1) ≤
      2*(H:ℝ)*(2*(H:ℝ)+1) := by
  let T := univ.filter fun i : Fin d =>
    (z-H ≤ i.val ∧ i.val < z) ∨ d-H ≤ i.val
  have hc : T.card ≤ 2*H := by
    have h : T.card ≤ (Ico (z-H) z ∪ Ico (d-H) d).card := by
      apply bfrCard
      intro i hi
      have hh := (mem_filter.mp hi).2
      simp only [mem_Ico,mem_union]
      omega
    refine h.trans ((card_union_le _ _).trans ?_)
    rw [Nat.card_Ico,Nat.card_Ico]; omega
  have hc' : (T.card:ℝ) ≤ 2*(H:ℝ) := by exact_mod_cast hc
  calc
    _ ≤ ∑ i : Fin d, (if i ∈ T then 2*(H:ℝ)+1 else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ T
      · rw [if_pos hi]
        refine le_trans (sum_le_sum (g := fun _ => (1:ℝ)) fun j hj => ?_) ?_
        · split <;> norm_num
        · rw [sum_const,nsmul_eq_mul,mul_one]
          exact_mod_cast bfrOut H i
      · rw [if_neg hi]
        apply le_of_eq
        refine sum_eq_zero fun j hj => ?_
        have hm := (mem_filter.mp hj).2
        simp only [T,mem_filter,mem_univ,true_and] at hi
        exact if_pos (by omega)
    _ = (T.card:ℝ)*(2*(H:ℝ)+1) := by
      rw [← sum_filter,show univ.filter (· ∈ T) = T by ext i; simp,sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc' (by positivity)

private lemma bfrNear {d : ℕ} (hd : 0 < d) (H t u : ℕ) (ht : t < u)
    (hu : u ≤ t+H) :
    (⟨u % d,Nat.mod_lt _ hd⟩ : Fin d) ∈ bfrGraph d H ⟨t % d,Nat.mod_lt _ hd⟩ := by
  simp only [bfrGraph,mem_filter,mem_univ,true_and]
  have ht' := Nat.mod_add_div t d
  have hu' := Nat.mod_add_div u d
  have hq := Nat.div_le_div_right ht.le (c:=d)
  by_cases h : t/d = u/d
  · rw [h] at ht'
    omega
  · have hmul : d*(t/d+1) ≤ d*(u/d) := Nat.mul_le_mul_left d (by omega)
    rw [Nat.mul_add,Nat.mul_one] at hmul
    omega

private lemma bfrRows (d : ℕ) (f : ℕ → ℝ) (m : ℕ) :
    ∑ t ∈ range (m*d), f t = ∑ i ∈ range m, ∑ j ∈ range d, f (i*d + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

private lemma bfrTotals (d : ℕ) (w : ℕ → ℕ → ℝ) (s : ℕ → ℝ)
    (r z : ℕ) (hz : z ≤ d) :
    (∑ t ∈ range (r*d), if t%d < z then s t*w (t/d) (t%d) else 0) =
    ∑ i ∈ range r, ∑ j ∈ range z, s (i*d+j)*w i j := by
  rw [bfrRows]
  refine sum_congr rfl fun i _ => ?_
  have hf : (range d).filter (fun j => j < z) = range z := by
    ext j; simp only [mem_filter,mem_range]; omega
  conv_rhs => rw [← hf,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp hj
  have hd : 0 < d := by omega
  rw [Nat.mul_add_mod_of_lt h, Nat.add_comm (i*d) j, Nat.add_mul_div_right j i hd,
    Nat.div_eq_of_lt h,zero_add, Nat.add_comm j (i*d)]

private lemma bfrDiff (f : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) :
    (∑ i ∈ Ico a b, f i) = (∑ i ∈ range b, f i) - ∑ i ∈ range a, f i := by
  rw [← sum_range_add_sum_Ico f h]; ring

theorem prefix_two_sparse_dense_rectangles :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m d : ℕ) (w : ℕ → ℕ → ℝ),
      (∀ i < m, ∀ j < d, 1/2 ≤ w i j ∧ w i j ≤ 1) →
      ∃ s : ℕ → ℕ → ℝ, (∀ i < m, ∀ j < d, s i j = 1 ∨ s i j = -1) ∧
        ∀ a b c z : ℕ, a ≤ b → b ≤ m → c ≤ z → z ≤ d →
          |∑ i ∈ Ico a b, ∑ j ∈ Ico c z, s i j*w i j| ≤ C := by
  obtain ⟨H,hH⟩ := prefix_two_sparse_star_neighbor_cuts
  let B := 264*(H:ℝ) + 66*(2*(H:ℝ)*(2*(H:ℝ)+1))
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨4*B,by positivity,?_⟩
  intro m d w hw
  by_cases hd : 0 < d
  · let e (t : ℕ) : Fin d := ⟨t%d,Nat.mod_lt _ hd⟩
    let v (t : ℕ) := w (t/d) (t%d)
    have hv (t : ℕ) (ht : t < m*d) : 1/2 ≤ v t ∧ v t ≤ 1 :=
      hw _ ((Nat.div_lt_iff_lt_mul hd).mpr ht) _ (Nat.mod_lt _ hd)
    obtain ⟨s,hsg,hrect⟩ := hH d (m*d) e v (bfrGraph d H)
      (fun t _ u _ => bfrNear hd H t u) hv
    refine ⟨fun i j => s (i*d+j),?_,?_⟩
    · intro i hi j hj
      exact hsg _ (lt_of_lt_of_le (show i*d+j < (i+1)*d by rw [Nat.succ_mul]; omega)
        (Nat.mul_le_mul_right d hi))
    have area (r z : ℕ) (hr : r ≤ m) (hz : z ≤ d) :
        |∑ i ∈ range r, ∑ j ∈ range z, s (i*d+j)*w i j| ≤ B := by
      have hp := hrect (r*d) (Nat.mul_le_mul_right _ hr)
        (univ.filter fun j : Fin d => j.val < z)
      simp only [mem_filter,mem_univ,true_and,e,v] at hp
      rw [← bfrTotals d w s r z hz]
      exact hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bfrCross H z hz) (by norm_num)))
    intro a b c z hab hbm hcz hzd
    have ham := hab.trans hbm
    have hcd := hcz.trans hzd
    simp_rw [bfrDiff _ c z hcz,sum_sub_distrib,bfrDiff _ a b hab]
    have h1 := abs_le.mp (area b z hbm hzd)
    have h2 := abs_le.mp (area b c hbm hcd)
    have h3 := abs_le.mp (area a z ham hzd)
    have h4 := abs_le.mp (area a c ham hcd)
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨fun _ _ => 1,fun _ _ _ _ => Or.inl rfl,?_⟩
    intro a b c z hab hbm hcz hzd
    have h : c = z := by omega
    simpa [h] using (show 0 ≤ 4*B by positivity)
