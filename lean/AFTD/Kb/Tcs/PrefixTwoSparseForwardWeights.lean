import AFTD.Prelude

/-!
# prefix_two_sparse_forward_weights

Topic: combinatorics   Node: 49991e8f7d91

Provenance: helper lemma. OP-4561, Section 6 of https://www.cs.toronto.edu/~nisarg/papers/prefix-beck-fiala.pdf. Original averaging estimate for the centered star signing argument in IN-3025.

There is a natural H such that for every natural n there is a nonnegative array W on pairs of natural numbers. Nonzero entries W(t,u) require t < u ≤ t+H. Each row and each column sums to at most 1 over indices less than n. If H ≤ t and t+H ≤ n, row t sums to 1 there. For all real sequences x and y on the naturals, the sum over 0 ≤ t,u < n of W(t,u) times (132 x(t) y(u) − 128 (x(t)+y(t)) x(u)) is at most one quarter the sum over 0 ≤ t < n of x(t)²+y(t)².
-/

open Finset
set_option maxHeartbeats 1200000

private lemma bfwPoint (u v r s : ℝ) :
    132*u*s - 128*(u+v)*r ≤ v^2/8 + 131072*((u-r)^2+(v-s)^2) := by
  linarith only [sq_nonneg (v-32*u),sq_nonneg (v-1024*(u-r)),
    sq_nonneg (4*u-16*(u-r)), sq_nonneg (6*u+11*(v-s)),
    sq_nonneg u,sq_nonneg (u-r),sq_nonneg (v-s)]

private noncomputable def bfwA (l i t : ℕ) : ℝ :=
  if i ≤ t ∧ t < i+l then 1/(l:ℝ) else 0

private lemma bfwAnn (l i t : ℕ) : 0 ≤ bfwA l i t := by
  unfold bfwA
  split <;> positivity

private lemma bfwAsplit {l : ℕ} (hl : 0 < l) (i t : ℕ) :
    bfwA (2*l) i t = (bfwA l i t + bfwA l (i+l) t) / 2 := by
  unfold bfwA
  push_cast
  split_ifs <;> first | omega | ring

private noncomputable def bfwM (n l : ℕ) (x : ℕ → ℝ) (i : ℕ) :=
  ∑ t ∈ range n, bfwA l i t * x t

private lemma bfwMsplit (n : ℕ) {l : ℕ} (hl : 0 < l) (x : ℕ → ℝ) (i : ℕ) :
    bfwM n (2*l) x i = (bfwM n l x i + bfwM n l x (i+l)) / 2 := by
  unfold bfwM
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [bfwAsplit hl]
  ring

private lemma bfwShift {n l : ℕ} {f : ℕ → ℝ} (hp : ∀ i, 0 ≤ f i) (hz : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ range n, f (i+l) ≤ ∑ i ∈ range n, f i := by
  have h := sum_range_add f l n
  rw [add_comm l n, sum_range_add] at h
  rw [show ∑ x ∈ range l, f (n + x) = 0 from sum_eq_zero fun i _ => hz _ (by omega)] at h
  simp_rw [add_comm l] at h
  linarith only [h, show 0 ≤ ∑ i ∈ range l, f i from sum_nonneg fun i _ => hp i]

private noncomputable def bfwEnergy (n l : ℕ) (x : ℕ → ℝ) :=
  ∑ i ∈ range n, (bfwM n l x i)^2

private lemma bfwDiff (n : ℕ) {l : ℕ} (hl : 0 < l) (x : ℕ → ℝ) :
    ∑ i ∈ range n, (bfwM n l x i - bfwM n l x (i+l))^2 ≤
    4 * (bfwEnergy n l x - bfwEnergy n (2*l) x) := by
  have h0 (i : ℕ) (hi : n ≤ i) : (bfwM n l x i)^2 = 0 := by
    have h : bfwM n l x i = 0 := by
      refine sum_eq_zero fun t ht => ?_
      have := mem_range.mp ht
      simp [bfwA, show ¬i ≤ t by omega]
    rw [h]; norm_num
  have h := bfwShift (l:=l) (fun i => sq_nonneg _) h0
  have h1 : ∑ i ∈ range n, (bfwM n l x i - bfwM n l x (i+l))^2 =
      ∑ i ∈ range n, (2*(bfwM n l x i)^2 + 2*(bfwM n l x (i+l))^2 -
          4*(bfwM n (2*l) x i)^2) := by
    refine sum_congr rfl fun i _ => ?_
    rw [bfwMsplit n hl]; ring
  rw [h1, sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  unfold bfwEnergy
  linarith only [h]

private lemma bfwFirst (n : ℕ) (x : ℕ → ℝ) :
    bfwEnergy n 1 x = ∑ t ∈ range n, (x t)^2 := by
  refine sum_congr rfl fun i hi => ?_
  unfold bfwM
  rw [sum_eq_single_of_mem i hi]
  · simp [bfwA]
  · intro t _ hti
    simp [bfwA]; intro a b; omega

private lemma bfwSmall (n h : ℕ) (x : ℕ → ℝ) :
    bfwEnergy n (2^h) x ≤ ∑ t ∈ range n, (x t)^2 := by
  induction h with
  | zero => exact (bfwFirst n x).le
  | succ h ih =>
    rw [pow_succ']
    have hm := bfwDiff n (by positivity : 0 < 2^h) x
    have hn : 0 ≤ ∑ i ∈ range n, (bfwM n (2^h) x i - bfwM n (2^h) x (i+2^h))^2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith only [hm,hn,ih]

private noncomputable def bfwB (n l t u : ℕ) :=
  ∑ i ∈ range n, bfwA l i t * bfwA l (i+l) u

private lemma bfwProd (n l : ℕ) (x y : ℕ → ℝ) :
    ∑ t ∈ range n, ∑ u ∈ range n, bfwB n l t u *
      (132*x t*y u - 128*(x t+y t)*x u) =
    ∑ i ∈ range n, (132 * bfwM n l x i * bfwM n l y (i+l) -
      128 * (bfwM n l x i + bfwM n l y i) * bfwM n l x (i+l)) := by
  unfold bfwB
  simp_rw [sum_mul]
  conv_lhs =>
    enter [2,t]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  unfold bfwM
  rw [← sum_add_distrib, mul_sum _ _ (132:ℝ), mul_sum _ _ (128:ℝ), sum_mul, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  ring

private noncomputable def bfwE (n h : ℕ) (x y : ℕ → ℝ) :=
  bfwEnergy n (2^h) x + bfwEnergy n (2^h) y

private lemma bfwLevel (n h : ℕ) (x y : ℕ → ℝ) :
    ∑ t ∈ range n, ∑ u ∈ range n, bfwB n (2^h) t u *
      (132*x t*y u - 128*(x t+y t)*x u) ≤
    (∑ t ∈ range n, (y t)^2)/8 +
    524288 * (bfwE n h x y - bfwE n (h+1) x y) := by
  rw [bfwProd]
  have hp := sum_le_sum (s:=range n) fun i _ => bfwPoint
    (bfwM n (2^h) x i) (bfwM n (2^h) y i)
    (bfwM n (2^h) x (i+2^h)) (bfwM n (2^h) y (i+2^h))
  rw [sum_add_distrib,← sum_div,← mul_sum,sum_add_distrib] at hp
  have hl : 0 < (2:ℕ)^h := by positivity
  have h1 := bfwDiff n hl x
  have h2 := bfwDiff n hl y
  have h3 := bfwSmall n h y
  unfold bfwE
  rw [pow_succ']
  unfold bfwEnergy at *
  linarith only [hp,h1,h2,h3]

private noncomputable def bfwK (n k t u : ℕ) :=
  (∑ h ∈ range k, bfwB n (2^h) t u)/(k:ℝ)

private lemma bfwBound (n k : ℕ) (hk : 4194304 ≤ k) (x y : ℕ → ℝ) :
    ∑ t ∈ range n, ∑ u ∈ range n, bfwK n k t u *
      (132*x t*y u - 128*(x t+y t)*x u) ≤
    (∑ t ∈ range n, ((x t)^2 + (y t)^2))/4 := by
  unfold bfwK
  simp_rw [div_mul_eq_mul_div, sum_mul, ← sum_div]
  conv_lhs =>
    enter [1,2,t]
    rw [sum_comm]
  have hk' : (4194304:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
  rw [sum_comm,div_le_iff₀ (by linarith : (0:ℝ)<k)]
  refine le_trans (sum_le_sum fun h _ => bfwLevel n h x y) ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,← mul_sum,
      show ∑ h ∈ range k, (bfwE n h x y - bfwE n (h+1) x y) =
      bfwE n 0 x y - bfwE n k x y from sum_range_sub' _ _,sum_add_distrib]
  have hn : 0 ≤ bfwE n k x y :=
    add_nonneg (sum_nonneg fun i _ => sq_nonneg _) (sum_nonneg fun i _ => sq_nonneg _)
  have hw : bfwE n 0 x y = ∑ t ∈ range n, (x t)^2 + ∑ t ∈ range n, (y t)^2 := by
    simp only [bfwE, pow_zero, bfwFirst]
  have hx := show 0 ≤ ∑ t ∈ range n, (x t)^2 from sum_nonneg fun i _ => sq_nonneg _
  have hy := show 0 ≤ ∑ t ∈ range n, (y t)^2 from sum_nonneg fun i _ => sq_nonneg _
  linarith only [hn,hw,hx, mul_le_mul_of_nonneg_right hk' hx, mul_le_mul_of_nonneg_right hk' hy]

private lemma bfwARow {l : ℕ} (hl : 0 < l) (n i : ℕ) :
    ∑ t ∈ range n, bfwA l i t ≤ 1 ∧
    (i+l ≤ n → ∑ t ∈ range n, bfwA l i t = 1) := by
  unfold bfwA
  rw [← sum_filter, sum_const, nsmul_eq_mul,mul_one_div]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : (range n).filter (fun t => i ≤ t ∧ t < i+l) ⊆ Ico i (i+l) := by
    intro t ht
    exact mem_Ico.mpr (mem_filter.mp ht).2
  constructor
  · rw [div_le_iff₀ hl', one_mul]
    exact_mod_cast (card_le_card hs).trans (by rw [Nat.card_Ico]; omega : #(Ico i (i+l)) ≤ l)
  · intro hn
    have he : (range n).filter (fun t => i ≤ t ∧ t < i+l) = Ico i (i+l) :=
      Subset.antisymm hs fun t ht => mem_filter.mpr ⟨mem_range.mpr
        ((mem_Ico.mp ht).2.trans_le hn), mem_Ico.mp ht⟩
    rw [he,Nat.card_Ico,Nat.add_sub_cancel_left,div_self hl'.ne']

private lemma bfwACol {l : ℕ} (hl : 0 < l) (n t p : ℕ) :
    ∑ i ∈ range n, bfwA l (i+p) t ≤ 1 ∧
    (p=0 → t<n → l ≤ t → ∑ i ∈ range n, bfwA l (i+p) t = 1) := by
  unfold bfwA
  rw [← sum_filter, sum_const,nsmul_eq_mul,mul_one_div]
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  have hs : (range n).filter (fun i => i+p ≤ t ∧ t < i+p+l) ⊆
      Ico (t+1-p-l) (t+1-p) := by
    intro i hi
    obtain ⟨h,h'⟩ := (mem_filter.mp hi).2
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  constructor
  · rw [div_le_iff₀ hl',one_mul]
    exact_mod_cast (card_le_card hs).trans (by rw [Nat.card_Ico]; omega :
      #(Ico (t+1-p-l) (t+1-p)) ≤ l)
  · intro hp hn ht
    have he : (range n).filter (fun i => i+p ≤ t ∧ t < i+p+l) =
        Ico (t+1-p-l) (t+1-p) := by
      refine Subset.antisymm hs fun i hi => ?_
      obtain ⟨h,h'⟩ := mem_Ico.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩
    rw [he,Nat.card_Ico,show t+1-p-(t+1-p-l)=l by omega,div_self hl'.ne']

private lemma bfwBbounds {l : ℕ} (hl : 0 < l) (n t : ℕ) :
    (∑ u ∈ range n, bfwB n l t u) ≤ 1 ∧
    (∑ u ∈ range n, bfwB n l u t) ≤ 1 ∧
    (l ≤ t → t+2*l ≤ n → (∑ u ∈ range n, bfwB n l t u) = 1) := by
  have hc := bfwACol hl n t 0
  simp only [add_zero] at hc
  unfold bfwB
  rw [sum_comm, sum_comm (s:=range n) (t:=range n)
    (f:=fun u i => bfwA l i u * bfwA l (i+l) t)]
  simp_rw [← mul_sum,← sum_mul]
  refine ⟨le_trans (sum_le_sum fun i _ => mul_le_of_le_one_right (bfwAnn l i t)
      (bfwARow hl n (i+l)).1) hc.1, ?_, ?_⟩
  · exact le_trans (sum_le_sum fun i _ => mul_le_of_le_one_left (bfwAnn l (i+l) t)
      (bfwARow hl n i).1) (bfwACol hl n t l).1
  · intro ht hn
    refine Eq.trans ?_ (hc.2 trivial (by omega) ht)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ≤ t
    · rw [(bfwARow hl n (i+l)).2 (by omega),mul_one]
    · simp [bfwA,hi]

theorem prefix_two_sparse_forward_weights :
    ∃ H : ℕ, ∀ n : ℕ, ∃ W : ℕ → ℕ → ℝ,
      (∀ t u, 0 ≤ W t u) ∧
      (∀ t u, W t u ≠ 0 → t < u ∧ u ≤ t + H) ∧
      (∀ t, (∑ u ∈ range n, W t u) ≤ 1) ∧
      (∀ u, (∑ t ∈ range n, W t u) ≤ 1) ∧
      (∀ t, H ≤ t → t+H ≤ n → (∑ u ∈ range n, W t u) = 1) ∧
      ∀ x y : ℕ → ℝ,
        ∑ t ∈ range n, ∑ u ∈ range n, W t u *
          (132*x t*y u - 128*(x t+y t)*x u) ≤
        (∑ t ∈ range n, ((x t)^2 + (y t)^2))/4 := by
  obtain ⟨k,hk⟩ : ∃ k : ℕ, 4194304 ≤ k := ⟨_,le_rfl⟩
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  refine ⟨2^k, fun n => ⟨bfwK n k, ?_,?_,?_,?_,?_,bfwBound n k hk⟩⟩
  · intro t u
    refine div_nonneg (sum_nonneg fun h _ => sum_nonneg fun i _ => ?_) hk'.le
    exact mul_nonneg (bfwAnn _ _ _) (bfwAnn _ _ _)
  · intro t u ht
    by_contra hn
    apply ht
    unfold bfwK bfwB
    rw [show ∑ h ∈ range k, ∑ i ∈ range n, bfwA (2^h) i t * bfwA (2^h) (i+2^h) u = 0 from ?_,
      zero_div]
    refine sum_eq_zero fun h hh => sum_eq_zero fun i _ => ?_
    have hm : 2 * (2:ℕ)^h ≤ 2^k := by
      rw [←pow_succ']
      exact Nat.pow_le_pow_right (by omega) (mem_range.mp hh)
    unfold bfwA
    split_ifs <;> first | omega | simp
  · intro t
    unfold bfwK
    rw [← sum_div, sum_comm,div_le_iff₀ hk',one_mul]
    refine le_trans (sum_le_sum fun h _ => (bfwBbounds (by positivity : 0 < 2^h) n t).1) ?_
    simp
  · intro t
    unfold bfwK
    rw [← sum_div, sum_comm,div_le_iff₀ hk',one_mul]
    refine le_trans (sum_le_sum fun h _ => (bfwBbounds (by positivity : 0 < 2^h) n t).2.1) ?_
    simp
  · intro t ht hn
    unfold bfwK
    rw [← sum_div,sum_comm]
    have he (h : ℕ) (hh : h ∈ range k) : (∑ u ∈ range n, bfwB n (2^h) t u) = 1 := by
      have hm : 2 * (2:ℕ)^h ≤ 2^k := by
        rw [←pow_succ']
        exact Nat.pow_le_pow_right (by omega) (mem_range.mp hh)
      exact (bfwBbounds (by positivity : 0 < 2^h) n t).2.2 (by omega) (by omega)
    rw [sum_congr rfl he,sum_const,card_range,nsmul_eq_mul,mul_one,div_self hk'.ne']
