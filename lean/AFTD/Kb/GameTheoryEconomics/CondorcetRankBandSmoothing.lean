import AFTD.Prelude

/-!
# condorcet_rank_band_smoothing

Topic: social_choice   Node: 96cb6b5c93a5

Provenance: helper lemma. OP-4157, IN-2670. Private-rank approach to condorcet_dimension_le_four. The opposition question is motivated by https://hexagonmath.org/pdf/2611.00898v1 and the upper bound https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/private_closure.md.

Let p,u,v be real lists on the first n indices with strictly positive weights p, increasing in the weak sense for v, and with every p-weighted prefix of u below or equal to that of v and equality for the total. A nonnegative stochastic matrix on those indices preserving the weights takes u to v.
-/

open Finset
namespace BandBalance
noncomputable section
set_option maxHeartbeats 1000000

def pre (p : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, p j
def inside (x y : ℕ → ℝ) (i j : ℕ) :=
  min (pre x (i+1)) (pre y (j+1)) - min (pre x i) (pre y (j+1)) -
  (min (pre x (i+1)) (pre y j) - min (pre x i) (pre y j))

variable {n : ℕ} {x y p u v : ℕ → ℝ}
lemma pre_step (x : ℕ → ℝ) (i : ℕ) : pre x (i+1)=pre x i+x i := sum_range_succ x i
lemma pre_mono (h : ∀ i<n, 0 ≤ x i) {i j : ℕ} (a : i≤j) (b : j≤n) :
    pre x i ≤ pre x j :=
  sum_le_sum_of_subset_of_nonneg (range_mono a)
    (fun k hk _ => h k ((mem_range.mp hk).trans_le b))

lemma inside_pos (xp : ∀ i<n, 0 ≤ x i) (yp : ∀ i<n, 0 ≤ y i)
    {i j} (hi : i<n) (hj : j<n) : 0 ≤ inside x y i j := by
  have a := pre_mono xp (Nat.le_succ i) hi
  have b := pre_mono yp (Nat.le_succ j) hj
  unfold inside
  simp only [min_def]
  split_ifs <;> linarith

lemma inside_sum (xp : ∀ i<n, 0 ≤ x i) (eq : pre x n=pre y n) {i} (hi : i<n) :
    (∑ j ∈ range n, inside x y i j) = x i := by
  let A := fun j => min (pre x (i+1)) (pre y j) - min (pre x i) (pre y j)
  change (∑ j ∈ range n, (A (j+1)-A j)) = _
  rw [sum_range_sub]
  have l : 0≤pre x i := by
    have r := pre_mono xp (Nat.zero_le i) hi.le
    simpa [pre] using r
  have z := pre_mono xp (Nat.le_succ i) hi
  have q : pre y 0=0 := by simp [pre]
  unfold A
  rw [← eq,q,min_eq_left (pre_mono xp hi le_rfl),min_eq_left (pre_mono xp hi.le le_rfl),
    min_eq_right (l.trans z),min_eq_right l,pre_step]
  ring

lemma inside_rev (x y : ℕ → ℝ) (i j : ℕ) : inside x y i j=inside y x j i := by
  unfold inside
  simp only [min_comm (pre x _) (pre y _)]
  ring

lemma inside_order (xp : ∀ i<n, 0 ≤ x i)
    (ord : ∀ k≤n, pre y k ≤ pre x k) {i j} (hi : i<n) (e : 0 < inside x y i j) :
    i≤j := by
  by_contra! h
  have a : pre y (j+1) ≤ pre x i := (ord _ (le_trans h hi.le)).trans
    (pre_mono xp h hi.le)
  have b : pre y j ≤ pre x i := (ord _ (h.le.trans hi.le)).trans (pre_mono xp h.le hi.le)
  have c := pre_mono xp (Nat.le_succ i) hi
  unfold inside at e
  rw [min_eq_right (a.trans c),min_eq_right a,min_eq_right (b.trans c),min_eq_right b] at e
  linarith

def move (x y u : ℕ → ℝ) (i j : ℕ) := inside x y i j/(u j-u i)

lemma transfers (hp : ∀ i<n, 0 < p i)
    (hx : ∀ i, x i=max (p i*(v i-u i)) 0)
    (hy : ∀ i, y i=max (p i*(u i-v i)) 0)
    (mono : ∀ i j, i≤j → j<n → v i≤v j)
    (ord : ∀ k≤n, pre y k ≤ pre x k) (eq : pre x n=pre y n) :
    (∀ i<n, ∀ j<n, 0 ≤ move x y u i j ∧ move x y u i j*(u j-u i)=inside x y i j) ∧
    (∀ i<n, (∑ j ∈ range n, (move x y u i j + move x y u j i)) ≤ p i) := by
  have xp (i) (_ : i<n) : 0≤x i := by rw [hx]; exact le_max_right ..
  have yp (i) (_ : i<n) : 0≤y i := by rw [hy]; exact le_max_right ..
  have up (i) (hi : i<n) (j) (hj : j<n) (h : 0 < inside x y i j) :
      u i<v i ∧ v i≤v j ∧ v j<u j := by
    have a := single_le_sum (f:=fun j => inside x y i j)
      (fun k hk => inside_pos xp yp hi (mem_range.mp hk)) (mem_range.mpr hj)
    have b := single_le_sum (f:=fun k => inside y x j k)
      (fun k hk => inside_pos yp xp hj (mem_range.mp hk)) (mem_range.mpr hi)
    rw [inside_sum xp eq hi,hx] at a
    rw [← inside_rev,inside_sum yp eq.symm hj,hy] at b
    refine ⟨?_,mono i j (inside_order xp ord hi h) hj,?_⟩
    · by_contra! l
      exact h.not_ge (a.trans (max_le (mul_nonpos_of_nonneg_of_nonpos
        (hp i hi).le (sub_nonpos.mpr l)) le_rfl))
    by_contra! l
    exact h.not_ge (b.trans (max_le (mul_nonpos_of_nonneg_of_nonpos
      (hp j hj).le (sub_nonpos.mpr l)) le_rfl))
  have ok (i) (hi : i<n) (j) (hj : j<n) :
      0 ≤ move x y u i j ∧ move x y u i j*(u j-u i)=inside x y i j := by
    obtain (z|z) := (inside_pos xp yp hi hj).eq_or_lt
    · simp [move,← z]
    obtain ⟨a,b,c⟩ := up i hi j hj z
    have h := sub_pos.mpr (a.trans (b.trans_lt c))
    exact ⟨div_nonneg z.le h.le,div_mul_cancel₀ _ h.ne'⟩
  refine ⟨ok,fun i hi => ?_⟩
  rcases lt_trichotomy (u i) (v i) with e|e|e
  · apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
    rw [sum_mul,← show x i=p i*(v i-u i) by
      rw [hx,max_eq_left (mul_nonneg (hp i hi).le (sub_nonneg.mpr e.le))],← inside_sum xp eq hi]
    refine sum_le_sum fun j hj => ?_
    have jn := mem_range.mp hj
    have a : inside x y j i = 0 := ((inside_pos xp yp jn hi).eq_or_lt.resolve_right
      fun z => e.asymm (up j jn i hi z).2.2).symm
    rw [show move x y u j i=0 by simp [move,a],add_zero]
    obtain (z|z) := (inside_pos xp yp hi jn).eq_or_lt
    · simp [move,← z]
    have l := up i hi j jn z
    rw [← (ok i hi j jn).2]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (l.2.1.trans l.2.2.le) _) (ok i hi j jn).1
  · have zero (j) (jn : j<n) : move x y u i j + move x y u j i = 0 := by
      have a : inside x y i j = 0 := ((inside_pos xp yp hi jn).eq_or_lt.resolve_right
        fun z => (up i hi j jn z).1.ne e).symm
      have b : inside x y j i = 0 := ((inside_pos xp yp jn hi).eq_or_lt.resolve_right
        fun z => (up j jn i hi z).2.2.ne e.symm).symm
      simp [move,a,b]
    rw [sum_eq_zero fun j hj => zero j (mem_range.mp hj)]
    exact (hp i hi).le
  apply le_of_mul_le_mul_right _ (sub_pos.mpr e)
  rw [sum_mul,← show y i=p i*(u i-v i) by
    rw [hy,max_eq_left (mul_nonneg (hp i hi).le (sub_nonneg.mpr e.le))],← inside_sum yp eq.symm hi]
  refine sum_le_sum fun j hj => ?_
  have jn := mem_range.mp hj
  have a : inside x y i j = 0 := ((inside_pos xp yp hi jn).eq_or_lt.resolve_right
    fun z => e.asymm (up i hi j jn z).1).symm
  rw [show move x y u i j=0 by simp [move,a],zero_add,← inside_rev]
  obtain (z|z) := (inside_pos xp yp jn hi).eq_or_lt
  · simp [move,← z]
  have l := up j jn i hi z
  rw [← (ok j jn i hi).2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (l.1.le.trans l.2.1) _) (ok j jn i hi).1
end
end BandBalance

open Finset BandBalance
set_option maxHeartbeats 800000

theorem condorcet_rank_band_smoothing (n : ℕ) (p u v : ℕ → ℝ)
    (hp : ∀ i<n, 0 < p i) (mono : ∀ i j, i≤j → j<n → v i≤v j)
    (h : ∀ k≤n, (∑ i ∈ range k, p i*u i) ≤ ∑ i ∈ range k, p i*v i)
    (total : (∑ i ∈ range n, p i*u i) = ∑ i ∈ range n, p i*v i) :
    ∃ K : ℕ → ℕ → ℝ, (∀ i<n, ∀ j<n, 0 ≤ K i j) ∧
      (∀ i<n, (∑ j ∈ range n, K i j)=1) ∧
      (∀ j<n, (∑ i ∈ range n, p i*K i j) = p j) ∧
      ∀ i<n, (∑ j ∈ range n, K i j*u j) = v i := by
  let x := fun i => max (p i*(v i-u i)) 0
  let y := fun i => max (p i*(u i-v i)) 0
  have e (i : ℕ) : x i-y i=p i*v i-p i*u i := by
    unfold x y
    simp only [max_def,mul_sub]
    split_ifs <;> linarith
  have sums (k : ℕ) :
      BandBalance.pre x k-BandBalance.pre y k=(∑ i ∈ range k, p i*v i)-(∑ i ∈ range k, p i*u i) := by
    unfold BandBalance.pre
    rw [← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => e i
  have eq : BandBalance.pre x n=BandBalance.pre y n := sub_eq_zero.mp (by rw [sums,total,sub_self])
  have ord (k : ℕ) (kn : k≤n) : BandBalance.pre y k≤BandBalance.pre x k :=
    sub_nonneg.mp (by rw [sums]; exact sub_nonneg.mpr (h k kn))
  obtain ⟨ok,cap⟩ := BandBalance.transfers hp (fun _ => rfl) (fun _ => rfl) mono ord eq
  let L := fun i j => BandBalance.move x y u i j + BandBalance.move x y u j i
  let d := fun i => p i - ∑ j ∈ range n, L i j
  let B := fun i j => L i j + if i=j then d i else 0
  have sym (i j : ℕ) : B i j=B j i := by
    by_cases h : i=j
    · subst j; rfl
    simp only [B,L,if_neg h,if_neg (Ne.symm h),add_zero]
    exact add_comm _ _
  have row (i) (hi : i<n) : (∑ j ∈ range n, B i j)=p i := by
    simp only [B,sum_add_distrib,sum_ite_eq,mem_range,if_pos hi,d]
    ring
  have pos (i) (hi : i<n) (j) (hj : j<n) : 0≤B i j := by
    have dd : 0≤d i := sub_nonneg.mpr (cap i hi)
    exact add_nonneg (add_nonneg (ok i hi j hj).1 (ok j hj i hi).1) (by split; exact dd; exact le_rfl)
  have avg (i) (hi : i<n) : (∑ j ∈ range n, B i j*u j)=p i*v i := by
    have a : (∑ j ∈ range n, B i j*(u j-u i))=x i-y i := by
      rw [← inside_sum (x:=x) (y:=y) (fun j _ => le_max_right ..) eq hi,
          ← inside_sum (x:=y) (y:=x) (fun j _ => le_max_right ..) eq.symm hi,
          ← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      have jn := mem_range.mp hj
      have b := (ok i hi j jn).2
      have c := (ok j jn i hi).2
      rw [inside_rev y,← b,← c]
      unfold B L
      split
      next z => rw [z]; ring
      ring
    simp only [mul_sub,sum_sub_distrib,← sum_mul,row i hi] at a
    linarith only [a,e i]
  refine ⟨fun i j => B i j/p i,fun i hi j hj => div_nonneg (pos i hi j hj) (hp i hi).le,
      fun i hi => ?_,fun j hj => ?_,fun i hi => ?_⟩
  · rw [← sum_div,row i hi,div_self (hp i hi).ne']
  · refine (sum_congr rfl (g:=fun i => B j i) ?_).trans (row j hj)
    intro i hi
    rw [mul_div_cancel₀ _ (hp i (mem_range.mp hi)).ne',sym]
  simp only [div_mul_eq_mul_div,← sum_div,avg i hi,mul_div_cancel_left₀ _ (hp i hi).ne']
