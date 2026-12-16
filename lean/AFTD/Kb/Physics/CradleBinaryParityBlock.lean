import AFTD.Prelude

/-!
# cradle_binary_parity_block

Topic: classical_mechanics   Node: f2ee5b4427a2

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Bias each target toward reducing its parity imbalance, apply one common floor offset from the thousand equally spaced choices and clip at the range reachable from the initial integer. Beyond four hundred sites no clipping is needed. Count the threshold crossings exactly to bound the average dot product.

Given N≥10⁷, a real path x through 2N steps with increments in [1/100,99/100], an integer z within two of x₀ and real c,d, there is an integer path v starting at z with increments 0 or 1 and |vᵢ−xᵢ|≤2 throughout. The sum of vᵢ−xᵢ over sites 1 through 2N with coefficient c at odd indices and d at even indices is at most −N(|c|+|d|)/2000.
-/

open Finset
set_option maxHeartbeats 2000000
namespace CradleBinary
noncomputable section
def dither (x : ℝ) (k : ℕ) := ⌊x+(k:ℝ)/1000⌋
def push (c : ℝ) := if 0 ≤ c then -(1/400:ℝ) else 1/400
def clip (z : ℤ) (i : ℕ) (v : ℤ) := max z (min (z+i) v)
def bit (z : ℤ) (i : ℕ) (x c : ℝ) (k : ℕ) := clip z i (dither (x+push c) k)

lemma mean (x : ℝ) :
    |(∑ k ∈ range 1000, (dither x k:ℝ))-1000*x| ≤ 1 := by
  let m := ⌊x⌋
  let r := 1000*(x-(m:ℝ))
  have lo : 0 ≤ r := by unfold r m;linarith only [Int.floor_le x]
  have hi : r < 1000 := by unfold r m;linarith only [Int.lt_floor_add_one x]
  let n := ⌊r⌋₊
  have a : (n:ℝ) ≤ r := Nat.floor_le lo
  have b : r < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have low : n ≤ 1000 := by exact_mod_cast (show (n:ℝ) ≤ 1000 by linarith)
  let S := Ico (1000-n) 1000
  have f (k : ℕ) (hk : k ∈ range 1000) :
      (dither x k:ℝ)=(m:ℝ)+(if k ∈ S then (1:ℝ) else 0) := by
    have pk := Nat.cast_nonneg (α:=ℝ) k
    have sk : (k:ℝ) < 1000 := by exact_mod_cast (mem_range.mp hk)
    unfold r at *
    split
    · rename_i e
      rw [mem_Ico] at e
      have q : (1000:ℝ) ≤ k+n := by exact_mod_cast (show 1000 ≤ k+n by omega)
      have eq : dither x k=m+1 := by
        rw [dither,Int.floor_eq_iff];push_cast
        constructor <;> linarith
      rw [eq];push_cast;rfl
    rename_i e
    rw [mem_Ico] at e
    rw [mem_range] at hk
    have q : (k:ℝ)+n+1 ≤ 1000 := by exact_mod_cast (show k+n+1 ≤ 1000 by omega)
    have eq : dither x k=m := by
      rw [dither,Int.floor_eq_iff]
      constructor <;> linarith
    rw [eq,add_zero]
  have sub : S ⊆ range 1000 := fun _ e => mem_range.mpr (mem_Ico.mp e).2
  have cnt : S.card=n := by unfold S;rw [Nat.card_Ico];omega
  rw [sum_congr rfl f,sum_add_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,sum_const,card_range,cnt,nsmul_eq_mul,nsmul_eq_mul]
  push_cast
  unfold r at *
  rw [abs_le]
  constructor <;> linarith

lemma small (c : ℝ) : -1/400 ≤ push c ∧ push c ≤ 1/400 := by
  unfold push;split <;> constructor <;> norm_num

lemma raw (x c : ℝ) (k : ℕ) (hk : k ∈ range 1000) :
    |(dither (x+push c) k:ℝ)-x| ≤ 2 := by
  have sk : (k:ℝ) < 1000 := by exact_mod_cast (mem_range.mp hk)
  have pk := Nat.cast_nonneg (α:=ℝ) k
  unfold dither
  rw [abs_le]
  constructor <;> linarith [(small c).1,(small c).2,
    Int.floor_le (x+push c+k/1000),Int.lt_floor_add_one (x+push c+k/1000)]

lemma track {z : ℤ} {x : ℝ} {i : ℕ}
    (lo : (z:ℝ)-2+i/100 ≤ x) (hi : x ≤ (z:ℝ)+2+99*i/100)
    (c : ℝ) (k : ℕ) (hk : k ∈ range 1000) :
    |(bit z i x c k:ℝ)-x| ≤ 2 := by
  have h := abs_le.mp (raw x c k hk)
  let v := dither (x+push c) k
  have a : (v:ℝ) ≤ x+2 := by unfold v;linarith
  have b : x-2 ≤ (v:ℝ) := by unfold v;linarith
  change |(↑(max z (min (z+i) v)):ℝ)-x| ≤ 2
  rw [abs_le,Int.cast_max,Int.cast_min,Int.cast_add,Int.cast_natCast]
  have p := Nat.cast_nonneg (α:=ℝ) i
  constructor
  · rw [le_sub_iff_add_le]
    exact le_max_of_le_right (le_min (by linarith) (by linarith))
  rw [sub_le_iff_le_add]
  exact max_le (by linarith) (min_le_of_right_le (by linarith))

lemma drift {z : ℤ} {x : ℝ} {i : ℕ}
    (lo : (z:ℝ)-2+i/100 ≤ x) (hi : x ≤ (z:ℝ)+2+99*i/100) (c : ℝ) :
    (∑ k ∈ range 1000, c*((bit z i x c k:ℝ)-x)) ≤
       -|c| + (if i < 400 then 3000*|c| else 0) := by
  split
  · apply le_trans (b:=∑ _k ∈ range 1000, |c| * 2)
    · apply sum_le_sum
      intro k hk
      apply le_trans (le_abs_self _)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (track lo hi c k hk) (abs_nonneg _)
    rw [sum_const,card_range,nsmul_eq_mul];push_cast;linarith [abs_nonneg c]
  rename_i a
  have pi : (400:ℝ) ≤ i := by exact_mod_cast (show 400 ≤ i by omega)
  have eq (k) (hk : k ∈ range 1000) : bit z i x c k=dither (x+push c) k := by
    let v := dither (x+push c) k
    have h : -2 ≤ (v:ℝ)-x ∧ (v:ℝ)-x ≤ 2 := abs_le.mp (raw x c k hk)
    have l : z ≤ v := by exact_mod_cast (show (z:ℝ) ≤ v by linarith)
    have u : v ≤ z+i := by exact_mod_cast (show (v:ℝ) ≤ z+(i:ℝ) by linarith)
    exact (congrArg (max z) (min_eq_right u)).trans (max_eq_right l)
  rw [←mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
    sum_congr rfl (fun k hk => congrArg Int.cast (eq k hk)),add_zero]
  push_cast
  have m := abs_le.mp (mean (x+push c))
  by_cases zc : 0 ≤ c
  · rw [abs_of_nonneg zc]
    rw [push,if_pos zc] at m ⊢
    linarith only [zc,mul_le_mul_of_nonneg_left m.2 zc]
  rw [abs_of_neg (lt_of_not_ge zc)]
  rw [push,if_neg zc] at m ⊢
  linarith only [lt_of_not_ge zc,mul_le_mul_of_nonpos_left m.1 (le_of_not_ge zc)]


lemma control {N : ℕ} {z : ℤ} {x : ℕ → ℝ}
    (z0 : |(z:ℝ)-x 0| ≤ 2)
    (diff : ∀ i, i < 2*N → 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100)
    (i) (hi : i ≤ 2*N) : (z:ℝ)-2+i/100 ≤ x i ∧ x i ≤ (z:ℝ)+2+99*i/100 := by
  induction i with
  | zero => rw [abs_le] at z0;push_cast;constructor <;> linarith
  | succ i ih =>
    have r := ih (by omega)
    have s := diff i hi
    push_cast;constructor <;> linarith

lemma select {N : ℕ} {z : ℤ} {x : ℕ → ℝ} (n : 10^7 ≤ N)
    (z0 : |(z:ℝ)-x 0| ≤ 2)
    (diff : ∀ i, i < 2*N → 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100)
    (c : ℝ) (s : ℕ) (hs : s ≤ 2) :
    (∑ k ∈ range 1000, c*(∑ j ∈ range N, ((bit z (2*j+s) (x (2*j+s)) c k:ℝ)-x (2*j+s)))) ≤
      -(N:ℝ)/2*|c| := by
  simp_rw [mul_sum]
  rw [sum_comm]
  let T := (range N).filter (fun j => 2*j+s < 400)
  have card : T.card ≤ 400 := by
    apply le_trans (card_le_card (show T ⊆ range 400 from ?_)) (card_range 400).le
    intro j hj
    exact mem_range.mpr (by have := (mem_filter.mp hj).2;omega)
  apply le_trans (b:=∑ j ∈ range N, (-|c|+(if 2*j+s < 400 then 3000*|c| else 0)))
  · apply sum_le_sum
    intro j hj
    have e := control z0 diff (2*j+s) (by rw [mem_range] at hj;omega)
    exact drift e.1 e.2 c
  rw [sum_add_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_range]
  change (N:ℝ)* -|c|+(T.card:ℝ)*(3000*|c|) ≤ _
  have a : (T.card:ℝ) ≤ 400 := by exact_mod_cast card
  have b : 10^7 ≤ (N:ℝ) := by exact_mod_cast n
  linarith only [mul_le_mul_of_nonneg_right a (abs_nonneg c),
    mul_le_mul_of_nonneg_right b (abs_nonneg c),abs_nonneg c]

lemma adjacent {z : ℤ} (i k : ℕ) (x y c d : ℝ)
    (h : 1/100 ≤ y-x ∧ y-x ≤ 99/100) :
    bit z i x c k ≤ bit z (i+1) y d k ∧ bit z (i+1) y d k ≤ bit z i x c k+1 := by
  have l : dither (x+push c) k ≤ dither (y+push d) k :=
    Int.floor_mono (by linarith [(small c).2,(small d).1] :
      x+push c+(k:ℝ)/1000 ≤ y+push d+(k:ℝ)/1000)
  have r : dither (y+push d) k ≤ dither (x+push c) k+1 := by
    unfold dither
    rw [←Int.floor_add_one]
    exact Int.floor_mono (by linarith [(small c).1,(small d).2])
  unfold bit clip
  omega
end
end CradleBinary

open CradleBinary

theorem cradle_binary_parity_block {N : ℕ} {z : ℤ} {x : ℕ → ℝ} (n : 10^7 ≤ N)
    (z0 : |(z:ℝ)-x 0| ≤ 2)
    (diff : ∀ i, i < 2*N → 1/100 ≤ x (i+1)-x i ∧ x (i+1)-x i ≤ 99/100)
    (c d : ℝ) :
    ∃ v : ℕ → ℤ, v 0=z ∧ (∀ i, i < 2*N → v i ≤ v (i+1) ∧ v (i+1) ≤ v i+1) ∧
      (∀ i, i ≤ 2*N → |(v i:ℝ)-x i| ≤ 2) ∧
      c*(∑ j ∈ Finset.range N, ((v (2*j+1):ℝ)-x (2*j+1))) +
      d*(∑ j ∈ Finset.range N, ((v (2*j+2):ℝ)-x (2*j+2))) ≤
        -((N:ℝ)/2000)*(|c|+|d|) := by
  let q := fun i : ℕ => if i%2=1 then c else d
  let v := fun (k i : ℕ) => CradleBinary.bit z i (x i) (q i) k
  let val := fun k =>
    c*(∑ j ∈ range N, ((v k (2*j+1):ℝ)-x (2*j+1))) +
    d*(∑ j ∈ range N, ((v k (2*j+2):ℝ)-x (2*j+2)))
  have ca : (∑ k ∈ range 1000, val k) ≤ -(N:ℝ)/2*|c|+ -(N:ℝ)/2*|d| := by
    have a (j) : q (2*j+1)=c := if_pos (by omega)
    have b (j) : q (2*j+2)=d := if_neg (by omega)
    simp only [val,v,a,b,sum_add_distrib]
    exact add_le_add (CradleBinary.select n z0 diff c 1 (by omega))
      (CradleBinary.select n z0 diff d 2 le_rfl)
  obtain ⟨k,hk,h⟩ := exists_min_image (range 1000) val ⟨0,mem_range.mpr (by norm_num)⟩
  have sum := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul] at sum
  push_cast at sum
  refine ⟨v k,?_,fun i hi => CradleBinary.adjacent i k _ _ _ _ (diff _ hi),?_,?_⟩
  · simp only [v,CradleBinary.bit,CradleBinary.clip,Int.natCast_zero,add_zero]
    omega
  · intro i hi
    have a := control z0 diff i hi
    exact track a.1 a.2 _ _ hk
  change val k ≤ _
  linarith only [sum,ca]
