import AFTD.Prelude
import AFTD.Kb.Tcs.PrefixTwoSparseBoxPrices

/-!
# prefix_two_sparse_price_drift

Topic: combinatorics   Node: 4c6aa93391ab

Provenance: helper lemma. IN-2935, OP-4561. Original reduction using prices for one-sided intervals as in https://arxiv.org/pdf/2202.02217 section 4.

Let n,d be natural numbers and u(t,i) a real n by d array with entries of absolute value at most one and products of distinct entries within each row (same time, different coordinates) nonpositive. Fix a real A ≥ 1. There are prices p(t,i) ≥ 1 and fractional signs |x(t)| ≤ 1 such that each time with |x(t)| ≠ 1 has price weighted sum ∑ᵢ u(t,i)p(t,i)=0. For each coordinate i on every half-open interval [l,r) of times with natural endpoints, the sum of x(t)u(t,i) is at most A times (3 minus the sum over all adjacent pairs of times inside that interval of the absolute price change in coordinate i divided by the larger price).
-/

set_option maxHeartbeats 1400000
namespace PBTime
open Finset
noncomputable section
variable {n d : ℕ}

def flow (x y : ℝ) : ℝ :=
  min 1 (max (-1) (y-x)) + (1 - x / max 1 (max x y))

theorem flow_mono {x y z : ℝ} (hx : 1 ≤ x) (hy : y ≤ z) :
    flow x y ≤ flow x z := by
  unfold flow
  exact add_le_add (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right hy x)))
    (sub_le_sub_left (div_le_div_of_nonneg_left (by linarith) (by positivity)
      (max_le_max le_rfl (max_le_max le_rfl hy))) _)

theorem flow_lower {x y : ℝ} (hx : 1 ≤ x) : -1 ≤ flow x y := by
  have h : x / max 1 (max x y) ≤ 1 :=
    (div_le_one (by positivity)).mpr ((le_max_left x y).trans (le_max_right _ _))
  unfold flow
  linarith [le_min (show (-1:ℝ) ≤ 1 by norm_num) (le_max_left (-1:ℝ) (y-x))]

theorem flow_pair {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    flow x y + flow y x = |x-y| / max x y ∧
    (x-1)*flow x y + (y-1)*flow y x ≤ 1 := by
  suffices hs : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      flow a b + flow b a = |a-b| / max a b ∧
      (a-1)*flow a b + (b-1)*flow b a ≤ 1 by
    rcases le_total x y with h|h
    · exact hs x y hx h
    · rw [add_comm, add_comm ((x-1)*_), abs_sub_comm, max_comm]
      exact hs y x hy h
  intro a b ha hab
  have hb : 0 < b := by linarith
  have e : max (-1:ℝ) (a-b) = -min 1 (b-a) := by
    rcases le_total 1 (b-a) with h|h
    · rw [min_eq_left h, max_eq_left (by linarith)]
    · rw [min_eq_right h, max_eq_right (by linarith)]; ring
  have h1 : max (-1:ℝ) (a-b) ≤ 1 := max_le (by norm_num) (by linarith)
  unfold flow
  rw [max_eq_right (show (-1:ℝ) ≤ b-a by linarith), min_eq_right h1, e,
      max_eq_right hab, max_eq_left hab, max_eq_right (ha.trans hab), div_self hb.ne',
      abs_of_nonpos (by linarith : a-b ≤ 0)]
  constructor
  · field_simp
    <;> ring
  · have h : (a-1)*(1-a/b) ≤ b-a := by
      have hb' : 0 ≤ 1-a/b := sub_nonneg.mpr ((div_le_one hb).mpr hab)
      calc
        _ ≤ b * (1-a/b) := mul_le_mul_of_nonneg_right (by linarith) hb'
        _ = b-a := by field_simp
    rcases le_total 1 (b-a) with ht|ht
    · rw [min_eq_left ht]
      linarith
    · rw [min_eq_right ht]
      nlinarith [sq_nonneg (a-b)]

def edge (p : Fin n → ℝ) (t a : Fin n) : ℝ :=
  if h : a.val+1 < n then
    (if t = a then flow (p a) (p ⟨a.val+1,h⟩) else 0) +
    (if t = ⟨a.val+1,h⟩ then flow (p ⟨a.val+1,h⟩) (p a) else 0)
  else 0

def press (p : Fin n → ℝ) (t : Fin n) : ℝ :=
  (∑ a, edge p t a) - 1/((n:ℝ)+1)

theorem press_mono (p q : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t)
    (he : p ≤ q) (t : Fin n) (ht : p t = q t) :
    press p t ≤ press q t := by
  unfold press
  refine sub_le_sub ?_ le_rfl
  apply sum_le_sum
  intro a _
  unfold edge
  split
  · apply add_le_add
    · split
      · subst t
        rw [← ht]
        exact flow_mono (hp _) (he _)
      · exact le_rfl
    · split
      · subst t
        rw [← ht]
        exact flow_mono (hp _) (he _)
      · exact le_rfl
  · exact le_rfl

theorem flow_cont : Continuous (fun q : ℝ × ℝ => flow q.1 q.2) := by
  unfold flow
  fun_prop (disch := intro x; positivity)

theorem press_cont (t : Fin n) : Continuous (fun p => press p t) := by
  unfold press
  refine Continuous.sub (continuous_finsetSum _ ?_) continuous_const
  intro a _
  unfold edge
  by_cases ha : a.val+1 < n
  · simp only [dif_pos ha]
    apply Continuous.add
    · split
      · unfold flow; fun_prop (disch := intro x; positivity)
      · exact continuous_const
    · split
      · unfold flow; fun_prop (disch := intro x; positivity)
      · exact continuous_const
  · simp only [dif_neg ha]
    exact continuous_const

theorem press_energy (p : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t) :
    (∑ t, (p t-1)*press p t) ≤
      (n:ℝ) - (∑ t, (p t-1)) / ((n:ℝ)+1) := by
  simp only [press, mul_sub, mul_one_div, sum_sub_distrib, ← sum_div, mul_sum]
  refine sub_le_sub ?_ le_rfl
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, (1:ℝ) := by
      apply sum_le_sum
      intro a _
      by_cases h : a.val+1 < n
      · simp only [edge, dif_pos h, mul_add, sum_add_distrib, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, if_true]
        exact (flow_pair (hp a) (hp ⟨a.val+1,h⟩)).2
      · simp [edge,h]
    _ = _ := by simp

def rel (p : Fin n → ℝ) (a : Fin n) : ℝ :=
  if h : a.val+1 < n then
    |p a - p ⟨a.val+1,h⟩| / max (p a) (p ⟨a.val+1,h⟩) else 0

theorem press_int (p : Fin n → ℝ) (hp : ∀ t, 1 ≤ p t) (l r : ℕ) :
    (∑ a ∈ univ.filter (fun a : Fin n => l ≤ a.val ∧ a.val+1 < r), rel p a) - 3 ≤
    ∑ t ∈ univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r), press p t := by
  let S := univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have hb (z : ℕ) : (∑ a : Fin n, if a.val+1=z then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : ∃ a : Fin n, a.val + 1 = z
    · obtain ⟨a,ha⟩ := h
      rw [sum_eq_single_of_mem a (mem_univ _)]
      · simp [ha]
      · intro b _ hne
        exact if_neg (by intro hc; exact hne (Fin.ext (by omega)))
    · push Not at h
      simp [h]
  have hsum : (∑ a ∈ univ.filter (fun a : Fin n => l ≤ a.val ∧ a.val+1 < r), rel p a) ≤
      (∑ t ∈ S, ∑ a, edge p t a) + 1 + 1 := by
    rw [sum_filter, sum_comm (s := S)]
    refine le_trans ?_ (add_le_add (add_le_add le_rfl (hb l)) (hb r))
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro a _
    by_cases h : a.val+1 < n
    · let b : Fin n := ⟨a.val+1,h⟩
      simp only [edge, rel, dif_pos h, sum_add_distrib, sum_ite_eq', S, mem_filter,
        mem_univ, true_and]
      have hh := (flow_pair (hp a) (hp b)).1
      have h1 : -1 ≤ flow (p a) (p b) := flow_lower (hp a)
      have h2 : -1 ≤ flow (p b) (p a) := flow_lower (hp b)
      dsimp only [b] at hh h1 h2
      split_ifs <;> first | omega | linarith
    · simp only [edge, rel, dif_neg h, ite_self, sum_const_zero]
      split_ifs <;> norm_num
  have hsize : (∑ _t ∈ S, 1/((n:ℝ)+1)) ≤ 1 := by
    rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_one (by positivity)]
    have hh : S.card ≤ n := by simpa using S.card_le_univ
    exact le_trans (Nat.cast_le.mpr hh) (by linarith)
  change _ ≤ ∑ t ∈ S, press p t
  simp only [press,sum_sub_distrib]
  linarith

end
end PBTime

open PBTime Finset

theorem prefix_two_sparse_price_drift {n d : ℕ}
    (u : Fin n → Fin d → ℝ) (hu : ∀ t i, |u t i| ≤ 1)
    (hpairs : ∀ t i j, i ≠ j → u t i * u t j ≤ 0) (A : ℝ) (hA : 1 ≤ A) :
    ∃ (p : Fin n → Fin d → ℝ) (x : Fin n → ℝ),
      (∀ t i, 1 ≤ p t i) ∧ (∀ t, |x t| ≤ 1) ∧
      (∀ t, |x t| ≠ 1 → ∑ i, u t i * p t i = 0) ∧
      ∀ (l r : ℕ) (i : Fin d),
        (∑ t ∈ Finset.univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r),
          x t * u t i) ≤ A * (3 - ∑ t ∈ Finset.univ.filter
            (fun t : Fin n => l ≤ t.val ∧ t.val+1 < r),
            if h : t.val+1 < n then
              |p t i - p ⟨t.val+1,h⟩ i| / max (p t i) (p ⟨t.val+1,h⟩ i) else 0) := by
  classical
  let B : ℝ := 2 + (n+1:ℝ) * (2*n*d+1)
  have hB : 1 < B := by dsimp [B]; nlinarith [show 0 ≤ (n+1:ℝ)*(2*n*d+1) by positivity]
  let U (t : Fin n) (v : Fin n × Fin d) : ℝ := if t = v.1 then u t v.2 else 0
  have hU : ∀ t i j, i ≠ j → U t i * U t j ≤ 0 := by
    rintro t ⟨k,i⟩ ⟨s,j⟩ h
    simp only [U]
    split_ifs with e f <;> try simp
    subst k s
    exact hpairs t i j (by intro hij; subst i; exact h rfl)
  let P (p : Fin n × Fin d → ℝ) (v : Fin n × Fin d) :=
    A * press (fun a => p (a,v.2)) v.1
  have hAc : 0 < A := by linarith
  have hc : Continuous P := by
    apply continuous_pi
    intro v
    exact continuous_const.mul ((press_cont v.1).comp
      (continuous_pi (fun a => continuous_apply (a,v.2))))
  obtain ⟨p,x,hp,hx,hs,hupp,hlow⟩ := prefix_two_sparse_box_prices B hB U hU P hc.continuousOn
    (by
      intro p hp q _ hpq i hi
      exact mul_le_mul_of_nonneg_left (press_mono (fun t => p (t,i.2))
        (fun t => q (t,i.2)) (fun t => hp.1 (t,i.2))
        (fun t => hpq (t,i.2)) i.1 hi) hAc.le)
  have hs' (t : Fin n) : x t * (∑ i, u t i * p (t,i)) = -|∑ i, u t i * p (t,i)| := by
    simpa [U,Fintype.sum_prod_type,ite_mul] using hs t
  have huv (v : Fin n × Fin d) : (∑ t, x t * U t v) = x v.1 * u v.1 v.2 := by
    simp [U, mul_ite]
  have htot : (∑ v, (p v-1)*(x v.1 * u v.1 v.2)) ≤ (n:ℝ)*d := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ _ : Fin n, (d:ℝ) := by
        refine sum_le_sum fun t _ => ?_
        have hh : (∑ i, x t * (u t i * p (t,i))) ≤ 0 := by
          rw [← mul_sum,hs']; exact neg_nonpos.mpr (abs_nonneg _)
        have hj : (∑ i, -(x t*u t i)) ≤ (d:ℝ) := by
          calc
            _ ≤ ∑ _i : Fin d, (1:ℝ) := by
              refine sum_le_sum fun i _ => ?_
              refine (neg_le_abs _).trans ?_
              rw [abs_mul]
              exact mul_le_one₀ (hx t) (abs_nonneg _) (hu t i)
            _ = _ := by simp
        have e : (∑ i, (p (t,i)-1)*(x t*u t i)) =
            (∑ i, x t * (u t i * p (t,i))) + (∑ i, -(x t*u t i)) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun i _ => by ring
        rw [e]
        linarith
      _ = _ := by simp
  have htotP : (∑ v, (p v-1)*P p v) ≤
      A * ((n:ℝ)*d - (∑ v, (p v - 1)) / ((n:ℝ)+1)) := by
    simp only [P,Fintype.sum_prod_type]
    simp_rw [mul_left_comm (_ - 1) A, ← mul_sum]
    rw [sum_comm, sum_comm (f := fun t i => p (t,i)-1)]
    refine mul_le_mul_of_nonneg_left ?_ hAc.le
    have hl := sum_le_sum (s := (univ : Finset (Fin d)))
      (fun i _ => press_energy (fun t => p (t,i)) (fun t => (hp (t,i)).1))
    simpa only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_div, mul_comm (d:ℝ) (n:ℝ)] using hl
  have hnon : 0 ≤ (∑ v, (p v-1)*(x v.1 * u v.1 v.2)) + (∑ v, (p v-1)*P p v) := by
    rw [← sum_add_distrib]
    refine sum_nonneg fun v _ => ?_
    rw [← mul_add, ← huv v]
    rcases (hp v).1.eq_or_lt with h|h
    · rw [← h]; simp
    exact mul_nonneg (by linarith) (hlow v h)
  have hsmall (v) : p v < B := by
    by_contra! h
    have he := single_le_sum (s := univ) (f := fun j => p j - 1)
      (fun j _ => sub_nonneg.mpr (hp j).1) (mem_univ v)
    have hbig : 2*(n:ℝ)*d+1 ≤ (∑ j, (p j - 1)) / ((n:ℝ)+1) := by
      rw [le_div_iff₀ (by positivity)]
      dsimp [B] at h
      linarith
    have hneg : A * ((n:ℝ)*d - (∑ j, (p j - 1)) / ((n:ℝ)+1)) ≤
        (n:ℝ)*d - (∑ j, (p j - 1)) / ((n:ℝ)+1) := by
      have : 0 ≤ (n:ℝ)*d := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hA)
        (show (n:ℝ)*d - (∑ j, (p j - 1)) / ((n:ℝ)+1) ≤ 0 by linarith)]
    linarith
  refine ⟨fun t i => p (t,i), x, fun t i => (hp (t,i)).1, hx, ?_, ?_⟩
  · intro t ht
    by_contra h
    have hh := congrArg abs (hs' t)
    simp only [abs_mul,abs_neg,abs_abs] at hh
    exact ht (mul_right_cancel₀ (abs_ne_zero.mpr h) (by simpa using hh))
  intro l r i
  have h := press_int (fun t => p (t,i)) (fun t => (hp (t,i)).1) l r
  let S := univ.filter (fun t : Fin n => l ≤ t.val ∧ t.val < r)
  have hsign : (∑ t ∈ S, x t * u t i) ≤ ∑ t ∈ S, -A * press (fun a => p (a,i)) t := by
    apply sum_le_sum
    intro t _
    have hu' := hupp (t,i) (hsmall _)
    rw [huv] at hu'
    dsimp [P] at hu'
    linarith
  rw [← mul_sum] at hsign
  refine hsign.trans ?_
  rw [neg_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (by simpa [rel,S,neg_sub] using neg_le_neg h) hAc.le
