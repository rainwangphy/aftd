import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prefix_two_sparse_weighted_scales

Topic: combinatorics   Node: 41217af46f72

Provenance: helper lemma. IN-2935, OP-4561. Original reduction using prices for one-sided intervals as in https://arxiv.org/pdf/2202.02217 section 4.

Let n,m be natural numbers, p a sequence of n real prices at least 1, H ≥ 0 real and a(j,t) real for natural j and t in Fin n. Suppose for each j<m every time interval [l,r) has sum at most H in a(j,·). Set z(j,x)=2(min(1,2^j/x)−min(1,2^j/(2x))). On any such interval the sum over times t and j<m of z(j,p(t)) a(j,t) is at most H times 2 plus 8H times the sum over consecutive pairs internal to the interval of the absolute price change divided by the larger price. Endpoints are natural numbers.
-/

noncomputable def PBScale (j : ℕ) (x : ℝ) : ℝ :=
  2 * (min 1 (2^j / x) - min 1 (2^j / 2 / x))

theorem PBScale_eq (j : ℕ) (x : ℝ) (hx : (2:ℝ)^j ≤ x) :
    PBScale j x = 2^j / x := by
  have h : 0 < x := lt_of_lt_of_le (by positivity) hx
  have a : 2^j / x ≤ 1 := (div_le_one h).mpr hx
  have b : 2^j / 2 / x ≤ 1 := (div_le_one h).mpr (by linarith)
  rw [PBScale,min_eq_right a,min_eq_right b]
  ring

namespace PBScale
open Finset

lemma nonneg (j : ℕ) {x : ℝ} (hx : 1 ≤ x) : 0 ≤ PBScale j x := by
  unfold PBScale
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  exact min_le_min le_rfl (div_le_div_of_nonneg_right (by linarith [show 0 < (2:ℝ)^j by positivity])
    (by linarith))

lemma total (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ j ∈ range m, PBScale j x) = 2 * min 1 (2^m / 2 / x) - 1/x := by
  induction m with
  | zero =>
    have a : 1 / 2 / x ≤ 1 := (div_le_one (by linarith : 0 < x)).mpr (by linarith)
    rw [sum_range_zero,pow_zero,min_eq_right a]
    ring
  | succ m ih =>
    rw [sum_range_succ,ih,PBScale,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    ring

lemma mass (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ j ∈ range m, PBScale j x) ≤ 2 := by
  rw [total m hx]
  have : 0 ≤ 1/x := by have : 0 < x := by linarith
                       positivity
  linarith [min_le_left (1:ℝ) (2^m / 2 / x)]

/-- Multiplication by the price recovers the length of the part of a dyadic interval
below the price. -/
lemma scaled (j : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    x * PBScale j x = 2 * (min x (2^j) - min x (2^j / 2)) := by
  have h : 0 < x := by linarith
  have u (c : ℝ) : x * min 1 (c/x) = min x c := by
    by_cases hc : c ≤ x
    · rw [min_eq_right ((div_le_one h).mpr hc),min_eq_right hc,mul_div_cancel₀ _ h.ne']
    rw [min_eq_left ((one_le_div h).mpr (le_of_not_ge hc)),min_eq_left (le_of_not_ge hc),mul_one]
  rw [PBScale,mul_left_comm,mul_sub,u,u]

lemma scaled_mono (j : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * PBScale j x ≤ y * PBScale j y := by
  rw [scaled j hx,scaled j (hx.trans hxy)]
  have hp : 0 < (2:ℝ)^j := by positivity
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  by_cases h : x ≤ 2^j / 2
  · rw [min_eq_left h,min_eq_left (show x ≤ 2^j by linarith),sub_self]
    exact sub_nonneg.mpr (min_le_min le_rfl (by linarith))
  rw [min_eq_right (le_of_not_ge h),min_eq_right (show (2:ℝ)^j / 2 ≤ y by linarith)]
  exact sub_le_sub (min_le_min hxy le_rfl) le_rfl

lemma change_le (m : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∑ j ∈ range m, |PBScale j x - PBScale j y|) ≤ 8 * (|x-y| / max x y) := by
  have hy := hx.trans hxy
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  let d := (y-x)/y
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hxy) py.le
  have hj (j) : PBScale j x - PBScale j y ≤ d * PBScale j x := by
    unfold d
    rw [div_mul_eq_mul_div,le_div_iff₀ py]
    linarith only [scaled_mono j hx hxy]
  have ht : (∑ j ∈ range m, PBScale j y) - (∑ j ∈ range m, PBScale j x) ≤ d := by
    rw [total m hy,total m hx]
    have hmin : min 1 ((2:ℝ)^m / 2 / y) ≤ min 1 (2^m / 2 / x) :=
      min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) px hxy)
    have h : 1/x - 1/y ≤ d := by
      calc
        _ = d/x := by unfold d; field_simp
        _ ≤ d := div_le_self hd hx
    linarith
  rw [max_eq_right hxy,abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub]
  calc
    _ ≤ ∑ j ∈ range m, (2*d * PBScale j x + (PBScale j y - PBScale j x)) := by
      refine sum_le_sum fun j _ => abs_le.mpr ⟨?_,?_⟩
      · linarith only [mul_nonneg hd (nonneg j hx)]
      · linarith only [hj j]
    _ = 2*d * (∑ j ∈ range m, PBScale j x) +
        ((∑ j ∈ range m, PBScale j y) - (∑ j ∈ range m, PBScale j x)) := by
      rw [sum_add_distrib,← mul_sum,sum_sub_distrib]
    _ ≤ 8*d := by
      linarith only [hd,ht,mul_le_mul_of_nonneg_left (mass m hx) hd]

lemma change (m : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (∑ j ∈ range m, |PBScale j x - PBScale j y|) ≤ 8 * (|x-y| / max x y) := by
  rcases le_total x y with h|h
  · exact change_le m hx h
  simpa only [abs_sub_comm y x,max_comm y x,fun j => abs_sub_comm (PBScale j y) (PBScale j x)]
    using change_le m hy h

end PBScale

namespace PBScale
open Finset
variable {n : ℕ}

def times (l r : ℕ) : Finset (Fin n) :=
  univ.filter fun t : Fin n => l ≤ t.val ∧ t.val < r

lemma insert_last (a : Fin n → ℝ) (l : ℕ) (t : Fin n) (hlt : l ≤ t.val) :
    (∑ i ∈ times l (t.val+1), a i) = (∑ i ∈ times l t.val, a i) + a t := by
  have eq : times l (t.val+1) = insert t (times l t.val) := by
    ext i
    simp only [times,mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  rw [eq,sum_insert (by simp [times]),add_comm]

lemma diag (n l : ℕ) : times (n:=n) l l = ∅ := by
  ext i
  simp [times]

noncomputable def buffer (a : Fin n → ℝ) (r : ℕ) :=
  (range (r+1)).sup' ⟨r,mem_range.mpr (by omega)⟩ (fun l => ∑ i ∈ times l r, a i)

lemma buffer_nn (a : Fin n → ℝ) (r : ℕ) : 0 ≤ buffer a r := by
  apply le_sup'_of_le _ (mem_range.mpr (show r < r+1 by omega))
  rw [diag,sum_empty]

lemma buffer_le (a : Fin n → ℝ) {H : ℝ}
    (ha : ∀ l r, (∑ i ∈ times l r, a i) ≤ H) (r : ℕ) : buffer a r ≤ H :=
  sup'_le _ _ (fun l _ => ha l r)

lemma buffer_step (a : Fin n → ℝ) (t : Fin n) :
    buffer a t.val + a t ≤ buffer a (t.val+1) := by
  obtain ⟨l,hl,he⟩ := (range (t.val+1)).exists_mem_eq_sup'
    ⟨t.val,mem_range.mpr (by omega)⟩ (fun l => ∑ i ∈ times l t.val, a i)
  have hlt := Nat.le_of_lt_succ (mem_range.mp hl)
  unfold buffer
  rw [he,← insert_last a l t hlt]
  exact le_sup' (fun l => ∑ i ∈ times l (t.val+1), a i)
    (mem_range.mpr (show l < t.val+1+1 by omega))

noncomputable def diff (u : Fin n → ℝ) (t : Fin n) :=
  if h : t.val+1 < n then |u t - u ⟨t.val+1,h⟩| else 0

lemma shift_pay {x y h H : ℝ} (hh : 0 ≤ h) (he : h ≤ H) :
    x*h ≤ y*h + H*|x-y| := by
  have hl := mul_le_mul_of_nonneg_right (le_abs_self (x-y)) hh
  have hu := mul_le_mul_of_nonneg_left he (abs_nonneg (x-y))
  linarith only [hl,hu]

/-- Summation by parts using the reflected suffix sum as a buffer. -/
lemma weighted (a u : Fin n → ℝ) {H : ℝ}
    (ha : ∀ l r, (∑ i ∈ times l r, a i) ≤ H) (hu : ∀ i, 0 ≤ u i)
    (l r : ℕ) (hle : l ≤ r) (hr : r < n) :
    (∑ i ∈ times l (r+1), u i * a i) ≤
      u ⟨r,hr⟩ * buffer a (r+1) + H * ∑ i ∈ times l r, diff u i := by
  induction r, hle using Nat.le_induction with
  | base =>
    rw [insert_last (fun i => u i * a i) l ⟨l,hr⟩ le_rfl,diag, sum_empty,
      sum_empty, zero_add,mul_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (le_trans
      (le_add_of_nonneg_left (buffer_nn a l)) (buffer_step a ⟨l,hr⟩)) (hu _)
  | succ r le ih =>
    have h : r < n := by omega
    let i : Fin n := ⟨r,h⟩
    let t : Fin n := ⟨r+1,hr⟩
    have e : diff u i = |u i - u t| := dif_pos hr
    rw [insert_last (fun i => u i * a i) l t (by dsimp [t]; omega),
        insert_last (diff u) l i le,e]
    have hstep := mul_le_mul_of_nonneg_left (buffer_step a t) (hu t)
    have hmid := shift_pay (x:=u i) (y:=u t) (buffer_nn a (r+1)) (buffer_le a ha _)
    change (∑ j ∈ times l (r+1), u j * a j) + u t * a t ≤
      u t * buffer a (r+1+1) + H * ((∑ j ∈ times l r, diff u j) + |u i - u t|)
    change u t * (buffer a (r+1) + a t) ≤ u t * buffer a (r+1+1) at hstep
    have hprev := ih h
    change (∑ j ∈ times l (r+1), u j * a j) ≤ u i * buffer a (r+1) +
      H * ∑ j ∈ times l r, diff u j at hprev
    linarith only [hstep,hmid,hprev]

end PBScale

namespace PBScale
open Finset
variable {n : ℕ}

noncomputable def rel (p : Fin n → ℝ) (t : Fin n) :=
  if h : t.val+1 < n then
    |p t - p ⟨t.val+1,h⟩| / max (p t) (p ⟨t.val+1,h⟩) else 0

lemma rel_nn (p : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t) (t : Fin n) :
    0 ≤ rel p t := by
  unfold rel
  split
  · exact div_nonneg (abs_nonneg _) ((le_trans zero_le_one (hp t)).trans (le_max_left _ _))
  exact le_rfl

lemma change_step (m : ℕ) (p : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t) (t : Fin n) :
    (∑ j ∈ range m, diff (fun i => PBScale j (p i)) t) ≤ 8 * rel p t := by
  by_cases h : t.val+1 < n
  · simpa only [diff,rel,dif_pos h] using change m (hp t) (hp ⟨t.val+1,h⟩)
  simp [diff,rel,h]

end PBScale

open PBScale Finset

theorem prefix_two_sparse_weighted_scales {n : ℕ} (m : ℕ)
    (p : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t) (H : ℝ) (hH : 0 ≤ H)
    (a : ℕ → Fin n → ℝ)
    (ha : ∀ j < m, ∀ (l r : ℕ),
      (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), a j t) ≤ H)
    (l r : ℕ) :
    (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
      ∑ j ∈ Finset.range m, PBScale j (p t) * a j t) ≤
    H * (2 + 8 * ∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val+1 < r),
      if h : t.val+1 < n then
        |p t - p ⟨t.val+1,h⟩| / max (p t) (p ⟨t.val+1,h⟩) else 0) := by
  let I := univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val+1 < r)
  change (∑ t ∈ times l r, ∑ j ∈ range m, PBScale j (p t) * a j t) ≤
    H * (2 + 8 * ∑ t ∈ I, rel p t)
  by_cases h : l < min r n
  · let k := min r n - 1
    have hk : k < n := by dsimp [k]; omega
    have hl : l ≤ k := by dsimp [k]; omega
    have he : times (n:=n) l r = times l (k+1) := by
      ext i
      simp only [times,mem_filter,mem_univ,true_and]
      dsimp [k]
      omega
    have hsub : times l k ⊆ I := by
      intro t ht
      simp only [times,I,mem_filter,mem_univ,true_and] at ht ⊢
      dsimp [k] at ht
      omega
    let D := fun j (i : Fin n) => diff (fun t => PBScale j (p t)) i
    have hd : (∑ j ∈ range m, ∑ i ∈ times l k, D j i) ≤ 8 * ∑ t ∈ I, rel p t := by
      rw [sum_comm]
      calc
        _ ≤ ∑ i ∈ times l k, 8 * rel p i := sum_le_sum fun t _ => change_step m p hp t
        _ ≤ _ := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left
            (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => rel_nn p hp i)) (by norm_num)
    let u (j : ℕ) (t : Fin n) := PBScale j (p t)
    let t : Fin n := ⟨k,hk⟩
    rw [he,sum_comm]
    calc
      _ ≤ ∑ j ∈ range m, (u j t * H + H * ∑ i ∈ times l k, D j i) := by
        refine sum_le_sum fun j hj => ?_
        have hu (i) : 0 ≤ u j i := nonneg j (hp i)
        refine (weighted (a j) (u j) (ha j (mem_range.mp hj)) hu l k hl hk).trans ?_
        exact add_le_add (mul_le_mul_of_nonneg_left
          (buffer_le (a j) (ha j (mem_range.mp hj)) (k+1)) (hu t)) le_rfl
      _ = (∑ j ∈ range m, u j t) * H + H * (∑ j ∈ range m, ∑ i ∈ times l k, D j i) := by
        rw [sum_add_distrib,← sum_mul,← mul_sum]
      _ ≤ 2 * H + H * (8 * ∑ i ∈ I, rel p i) := add_le_add
        (mul_le_mul_of_nonneg_right (mass m (hp t)) hH) (mul_le_mul_of_nonneg_left hd hH)
      _ = _ := by ring
  have he : times (n:=n) l r = ∅ := by
    ext t
    simp only [times,mem_filter,mem_univ,true_and,notMem_empty,iff_false]
    omega
  rw [he,sum_empty]
  exact mul_nonneg hH (add_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (sum_nonneg fun i _ => rel_nn p hp i)))
