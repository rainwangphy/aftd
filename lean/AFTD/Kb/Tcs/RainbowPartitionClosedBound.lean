import AFTD.Prelude
import AFTD.Kb.Tcs.RainbowPartitionRepresentatives
import AFTD.Kb.Tcs.RainbowPartitionJointLayers

/-!
# rainbow_partition_closed_bound

Topic: combinatorics   Node: d7f1637e66b1

Provenance: helper lemma. AFTD OP-4569, rainbow_perfect_matching_partition_bound, proposed exact threshold motivated by Question 21 of https://arxiv.org/pdf/2610.06125#page=22 and the partition-free extremal problem in https://arxiv.org/pdf/1706.00215#page=2 . See state/techniques/2026-12-27-op-87.md and experiment 85383.

Let H be a family of subsets of an m-element set, m at least two, excluding the empty set, closed under complements, containing no two disjoint sets and their union. Write k for the integer part of (m−1)/3. Then half the size of H is at most the sum of binomial coefficients of order m−1 from k+1 through 2k+1. This counts both orientations of the partition-free representatives for OP-4569.
-/

namespace RainbowLayer
open Finset

def w (m i : ℕ) : ℚ := Nat.choose m i
def tailW (m s : ℕ) : ℚ := ∑ i ∈ range (s-1), w m i
def goal (m : ℕ) : ℕ := ∑ j ∈ Icc ((m-1)/3+1) (2*((m-1)/3)+1), Nat.choose (m-1) j
def middle (m s : ℕ) : ℚ := ∑ i ∈ Icc (s+1) (m-s-1), w m i
def inside (m s : ℕ) := Icc (s+2) (m-s-2)
def y {m} (H : Finset (Patch m)) (i : ℕ) : ℚ := 1 - density H i
def cost {m} (H : Finset (Patch m)) (s : ℕ) : ℚ :=
  ∑ i ∈ Icc (s+1) (m-s-1), w m i * y H i

end RainbowLayer

namespace RainbowLayer
open Finset

/-- When B is present, at most one of the pairs BC and BA is present. -/
lemma arms {m : ℕ} (H : Finset (Patch m)) (A B C : Patch m)
    (bad : B ∈ H → C ∈ H → A ∈ H → False) :
    patchBit H A + patchBit H B + patchBit H C ≤ 2 ∧
      patchBit H B * patchBit H C + patchBit H B * patchBit H A ≤ patchBit H B := by
  by_cases b : B ∈ H
  · have r := marked_pair H B C A bad
    have e : patchBit H B = 1 := by simp [patchBit,b]
    simp only [e,one_mul] at r ⊢
    exact ⟨by linarith only [r],by linarith only [r]⟩
  have e : patchBit H B = 0 := by simp [patchBit,b]
  constructor
  · linarith only [e,marked_bit_le H A,marked_bit_le H C]
  simp [e]

/-- A short part U occurring forces one absence in each of the pairs
(B,V) and (C,W). If U is absent, B and C may both occur. -/
lemma short_loss {m : ℕ} (H : Finset (Patch m)) (U B C V W : Patch m)
    (p : U ∈ H → B ∈ H → V ∈ H → False)
    (q : U ∈ H → C ∈ H → W ∈ H → False) :
    patchBit H U + patchBit H B + patchBit H C + patchBit H V + patchBit H W ≤ 3 + patchBit H B * patchBit H C := by
  by_cases u : U ∈ H
  · have r := marked_pair H U B V p
    have t := marked_pair H U C W q
    have e : patchBit H U = 1 := by simp [patchBit,u]
    have nn : 0 ≤ patchBit H B * patchBit H C := by
      unfold patchBit
      split_ifs <;> norm_num
    simp only [e,one_mul] at r t ⊢
    linarith only [r,t,nn]
  have e : patchBit H U = 0 := by simp [patchBit,u]
  have both : patchBit H B + patchBit H C ≤ 1 + patchBit H B * patchBit H C := by
    by_cases b : B ∈ H
    · simp [show patchBit H B = 1 by simp [patchBit,b]]
    simpa only [show patchBit H B = 0 by simp [patchBit,b],zero_add,zero_mul,add_zero] using
      marked_bit_le H C
  linarith only [e,both,marked_bit_le H V,marked_bit_le H W]

/-- In a split of sizes s,t,t, retain the joint density p of the two
t-parts when also counting the losses from shortening the first part. -/
lemma equal_sides {m s t : ℕ} (hs : 1 ≤ s) (hm : m = s + 2*t)
    (H : Finset (Patch m)) (h : Closed H) :
    ∃ p : ℚ, density H s + 2*density H t ≤ 2 ∧
      p + density H s ≤ 1 ∧ (s = t → 2*p ≤ density H t) ∧
      density H (s-1) + 2*density H t + 2*density H (t+1) ≤ 3+p := by
  obtain ⟨B,_,b⟩ := Finset.exists_subset_card_eq
    (show t ≤ (univ : Patch m).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨C,cb,c⟩ := Finset.exists_subset_card_eq
    (show t ≤ (Bᶜ).card by rw [card_compl,Fintype.card_fin]; omega)
  have bc : Disjoint B C := disjoint_left.mpr fun _ r z => mem_compl.mp (cb z) r
  let A := (B ∪ C)ᶜ
  have a : A.card = s := by
    unfold A
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint bc]
    omega
  have ab : Disjoint A B := disjoint_left.mpr fun _ r z =>
    mem_compl.mp r (mem_union_left _ z)
  have ac : Disjoint A C := disjoint_left.mpr fun _ r z =>
    mem_compl.mp r (mem_union_right _ z)
  obtain ⟨U,ua,u⟩ := Finset.exists_subset_card_eq (show s-1 ≤ A.card by omega)
  have ub : Disjoint U B := ab.mono_left ua
  have uc : Disjoint U C := ac.mono_left ua
  let V := (U ∪ B)ᶜ
  let W := (U ∪ C)ᶜ
  have v : V.card = t+1 := by
    unfold V
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint ub]
    omega
  have w : W.card = t+1 := by
    unfold W
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint uc]
    omega
  have both (σ : Equiv.Perm (Fin m)) :=
    arms H (A.image σ) (B.image σ) (C.image σ) (marked_ban h σ bc)
  refine ⟨mean (fun σ => patchBit H (B.image σ) * patchBit H (C.image σ)),?_,?_,?_,?_⟩
  · have r := mean_le fun σ => (both σ).1
    rw [mean_plus,mean_plus,mean_const,single,a,single,b,single,c] at r
    linarith only [r]
  · have r := mean_le fun σ =>
      marked_pair H (B.image σ) (C.image σ) (A.image σ) (marked_ban h σ bc)
    rw [mean_plus,mean_const,single,a] at r
    exact r
  · intro eq
    have r := mean_le fun σ => (both σ).2
    rw [mean_plus,single,b,pair H ab.symm bc rfl ((a.trans eq).trans c.symm)] at r
    rw [two_mul]
    exact r
  have r := mean_le fun σ =>
    short_loss H (U.image σ) (B.image σ) (C.image σ) (V.image σ) (W.image σ)
      (marked_ban h σ ub) (marked_ban h σ uc)
  rw [mean_plus,mean_plus,mean_plus,mean_plus,mean_plus,mean_const,
    single,u,single,b,single,c,single,v,single,w] at r
  linarith only [r]

lemma zero_joint {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s)
    (H : Finset (Patch m)) (h : Closed H) :
    3*density H s ≤ 2 ∧
      2*density H (s-1) ≤ 3*(1-density H s)-1+4*(1-density H (s+1)) := by
  obtain ⟨p,top,_,joint,short⟩ := equal_sides hs (show m = s + 2*s by omega) H h
  exact ⟨by linarith only [top],by linarith only [short,joint rfl]⟩

lemma two_joint {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+2)
    (H : Finset (Patch m)) (h : Closed H) :
    density H s ≤ 2*(1-density H (s+1)) ∧
      density H (s-1) + density H s ≤ 2*(1-density H (s+1))+2*(1-density H (s+2)) := by
  obtain ⟨p,top,joint,_,short⟩ :=
    equal_sides hs (show m = s + 2*(s+1) by omega) H h
  change density H (s-1) + 2*density H (s+1) + 2*density H (s+2) ≤ 3+p at short
  exact ⟨by linarith only [top],by linarith only [short,joint]⟩

end RainbowLayer

namespace RainbowLayer
open Finset

lemma budget_nn (m i : ℕ) : 0 ≤ w m i := by
  unfold w
  positivity

lemma budget_step {m i : ℕ} (h : i ≤ m) :
    ((i : ℚ) + 1) * w m (i+1) = ((m : ℚ) - i) * w m i := by
  unfold w
  rw [mul_comm, mul_comm ((m : ℚ) - i), ← Nat.cast_sub h]
  exact_mod_cast Nat.choose_succ_right_eq m i

lemma budget_prev {m s : ℕ} (h : 1 ≤ s) (k : s ≤ m) :
    ((m : ℚ) - s + 1) * w m (s-1) = (s : ℚ) * w m s := by
  have e := budget_step (m := m) (i := s-1) (by omega)
  rw [Nat.sub_add_cancel h,Nat.cast_sub h,Nat.cast_one] at e
  linarith only [e]

lemma budget_next {m s : ℕ} (k : s+1 ≤ m) :
    ((s : ℚ) + 2) * w m (s+2) = ((m : ℚ) - s - 1) * w m (s+1) := by
  have e := budget_step (m := m) (i := s+1) k
  rw [Nat.add_assoc,show (1:ℕ)+1 = 2 by rfl,Nat.cast_add,Nat.cast_one] at e
  linarith only [e]

/-- Telescoping the adjacent layer identity gives a common bound for
the initial segment, including its zero layer. -/
lemma budget_sum {m i : ℕ} (h : i ≤ m) :
    ((m : ℚ) + 1 - 2*i) * (∑ j ∈ range i, w m j) ≤ (i : ℚ) * w m i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have k : i ≤ m := by omega
    have p : 0 ≤ ∑ j ∈ range i, w m j := sum_nonneg (fun j _ => budget_nn m j)
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [ih k,budget_step k,p,budget_nn m i]

lemma budget_tail {m s : ℕ} (h : 1 ≤ s) (k : s ≤ m) :
    ((m : ℚ) + 1 - 2*s) * (tailW m s + w m (s-1)) ≤ (s : ℚ) * w m s := by
  unfold tailW
  rw [← sum_range_succ,Nat.sub_add_cancel h]
  exact budget_sum k

lemma budget_doubled {m s : ℕ} (h : 1 ≤ s) (k : 3*s ≤ m) :
    2 * w m (s-1) ≤ w m s := by
  have a : (3 : ℚ) * s ≤ m := by exact_mod_cast k
  have b : (2 : ℚ) * s ≤ (m : ℚ) - s + 1 := by linarith only [a]
  have c : 0 < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
  apply le_of_mul_le_mul_left _ c
  linarith only [budget_prev (m := m) h (by omega),
    mul_le_mul_of_nonneg_right b (budget_nn m (s-1))]

lemma weight0 {m s : ℕ} (hs : 3 ≤ s) (hm : m = 3*s) :
    3*w m (s-1) ≤ 2*w m s ∧
    2*(tailW m s + w m (s-1)) ≤ w m (s+1) ∧
    2*tailW m s ≤ w m (s+2) := by
  have a : (m : ℚ) = 3*s := by exact_mod_cast hm
  have b : (3 : ℚ) ≤ s := by exact_mod_cast hs
  have e := budget_step (i := s) (m := m) (by omega)
  have g := budget_tail (s := s) (m := m) (by omega) (by omega)
  have r := budget_next (s := s) (m := m) (by omega)
  rw [a] at e g r
  have mid : 2*(tailW m s + w m (s-1)) ≤ w m (s+1) := by
    apply le_of_mul_le_mul_left _ (show 0 < (s : ℚ) + 1 by positivity)
    linarith only [e,g]
  have up : w m (s+1) ≤ w m (s+2) := by
    apply le_of_mul_le_mul_left _ (show 0 < (s : ℚ) + 2 by positivity)
    linarith only [r,mul_le_mul_of_nonneg_right b (budget_nn m (s+1))]
  refine ⟨?_,mid,?_⟩
  · linarith only [budget_doubled (m := m) (s := s) (by omega) (by omega),budget_nn m s]
  linarith only [mid,up,budget_nn m (s-1)]

lemma weight1 {m s : ℕ} (hs : 3 ≤ s) (hm : m = 3*s+1) :
    2*w m (s-1) ≤ 3/2*w m s ∧
    3/2*w m s + tailW m s ≤ w m (s+1) ∧
    2*(2*w m (s-1) + tailW m s) ≤ w m (s+2) := by
  have a : (m : ℚ) = 3*s+1 := by exact_mod_cast hm
  have b : (3 : ℚ) ≤ s := by exact_mod_cast hs
  have p : 1 ≤ s := by omega
  have e := budget_step (i := s) (m := m) (by omega)
  have g := budget_sum (i := s-1) (m := m) (by omega)
  have r := budget_next (s := s) (m := m) (by omega)
  have q := budget_prev (m := m) p (by omega)
  rw [a] at e r q
  rw [a,Nat.cast_sub p,Nat.cast_one] at g
  have u := budget_doubled (m := m) p (by omega)
  have n : 0 ≤ tailW m s := sum_nonneg (fun i _ => budget_nn m i)
  have t : 2*((s : ℚ)+1)*tailW m s ≤ ((s : ℚ)-1)*w m s := by
    unfold tailW at n ⊢
    linarith only [g,n,mul_le_mul_of_nonneg_left u (show 0 ≤ (s : ℚ)-1 by linarith only [b])]
  refine ⟨?_,?_,?_⟩
  · linarith only [u,budget_nn m s]
  · apply le_of_mul_le_mul_left _ (show 0 < (s : ℚ) + 1 by positivity)
    linarith only [t,e]
  · have z := mul_nonneg (mul_nonneg (show 0 ≤ (s : ℚ)-1 by linarith only [b])
        (show 0 ≤ (s : ℚ)-2 by linarith only [b])) (budget_nn m s)
    have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ (s : ℚ)+2 by positivity)
    have q' := congrArg (fun x : ℚ => ((s : ℚ)+2)*x) q
    have r' := congrArg (fun x : ℚ => ((s : ℚ)+1)*x) r
    have e' := congrArg (fun x : ℚ => (s : ℚ)*x) e
    apply le_of_mul_le_mul_left _ (show 0 < ((s : ℚ)+1)*((s : ℚ)+2) by positivity)
    linarith only [z,t',q',r',e']

lemma weight2 {m s : ℕ} (hs : 2 ≤ s) (hm : m = 3*s+2) :
    w m (s-1) ≤ w m s ∧
    2*w m s ≤ w m (s+1) ∧
    4*(w m (s-1) + tailW m s) ≤ w m (s+2) := by
  have a : (m : ℚ) = 3*s+2 := by exact_mod_cast hm
  have e := budget_step (i := s) (m := m) (by omega)
  have g := budget_tail (s := s) (m := m) (by omega) (by omega)
  have r := budget_next (s := s) (m := m) (by omega)
  rw [a] at e g r
  have mid : 2*w m s = w m (s+1) := by
    apply mul_left_cancel₀ (show (s : ℚ) + 1 ≠ 0 by positivity)
    linarith only [e]
  have n : 0 ≤ tailW m s := sum_nonneg (fun i _ => budget_nn m i)
  refine ⟨?_,mid.le,?_⟩
  · linarith only [budget_doubled (m := m) (s := s) (by omega) (by omega),budget_nn m s]
  rw [← mid] at r
  apply le_of_mul_le_mul_left _ (show 0 < (s : ℚ) + 2 by positivity)
  linarith only [r,g,n,budget_nn m (s-1),budget_nn m s]

end RainbowLayer

namespace RainbowLayer
open Finset

/-- Splitting each middle layer according to membership of one point
gives two equal sums, by reflecting the layer index. -/
lemma target_middle {m s : ℕ} (hm : 0 < m) :
    middle m s = 2 * ∑ i ∈ Icc (s+1) (m-s-1), w (m-1) i := by
  let I := Icc (s+1) (m-s-1)
  have reflect (i : ℕ) (hi : i ∈ I) : m-i ∈ I := by
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  have twice (i : ℕ) (hi : i ∈ I) : m-(m-i) = i := by
    have := mem_Icc.mp hi
    omega
  have swap : (∑ i ∈ I, w (m-1) (i-1)) = ∑ i ∈ I, w (m-1) i := by
    refine sum_bij' (fun i _ => m-i) (fun i _ => m-i) reflect reflect twice twice ?_
    intro i hi
    have := mem_Icc.mp hi
    unfold w
    rw [Nat.choose_symm_of_eq_add (show m-1 = (i-1) + (m-i) by omega)]
  calc
    middle m s = ∑ i ∈ I, (w (m-1) (i-1) + w (m-1) i) := by
      unfold middle
      refine sum_congr rfl ?_
      intro i hi
      have := mem_Icc.mp hi
      unfold w
      rw [Nat.choose_eq_choose_pred_add hm (show 0 < i by omega), Nat.cast_add]
    _ = _ := by rw [sum_add_distrib, swap, two_mul]

/-- The equivalent closed interval includes both equal boundary weights. -/
lemma target_middle_closed {m s : ℕ} (hs : 1 ≤ s) (hm : 2*s < m) :
    middle m s = 2 * (∑ i ∈ Icc s (m-s-1), w (m-1) i) -
      2 * w (m-1) s := by
  have e : Icc s (m-s-1) = insert s (Icc (s+1) (m-s-1)) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  have out : s ∉ Icc (s+1) (m-s-1) := by simp
  rw [target_middle (by omega : 0 < m), e, sum_insert out]
  ring

lemma target_cast (m : ℕ) :
    (goal m : ℚ) = ∑ j ∈ Icc ((m-1)/3+1) (2*((m-1)/3)+1), w (m-1) j := by
  unfold goal w
  rw [Nat.cast_sum]

lemma target0 {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s) :
    2 * (goal m : ℚ) = middle m s + 2 * w m s * (2/3) := by
  have a : w m s = w (m-1) (s-1) + w (m-1) s := by
    unfold w
    rw [Nat.choose_eq_choose_pred_add (by omega : 0 < m) hs, Nat.cast_add]
  have b : w m s = 3 * w (m-1) (s-1) := by
    have e : m.choose s = 3 * (m-1).choose (s-1) := by
      rw [hm]
      exact Nat.choose_mul_right (by omega : s ≠ 0)
    unfold w
    exact_mod_cast e
  have lo : (m-1)/3+1 = s := by omega
  have hi : 2*((m-1)/3)+1 = m-s-1 := by omega
  rw [target_cast, lo, hi, target_middle_closed hs (by omega : 2*s < m)]
  linarith only [a,b]

lemma target1 {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+1) :
    2 * (goal m : ℚ) = middle m s + 2 * w m s * ((s:ℚ)/m) := by
  have edge : w (m-1) (m-s) = w m s * ((s : ℚ)/m) := by
    have mp : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [← mul_div_assoc, eq_div_iff mp]
    have e := Nat.add_one_mul_choose_eq (m-1) (s-1)
    rw [show m-1+1 = m by omega,show s-1+1 = s by omega] at e
    unfold w
    rw [Nat.choose_symm_of_eq_add (show m-1 = (m-s) + (s-1) by omega), mul_comm]
    exact_mod_cast e
  have e : Icc ((m-1)/3+1) (2*((m-1)/3)+1) =
      insert (m-s) (Icc (s+1) (m-s-1)) := by
    ext i
    simp only [mem_Icc,mem_insert]
    omega
  have out : m-s ∉ Icc (s+1) (m-s-1) := by
    simp only [mem_Icc]
    omega
  rw [target_cast, e, sum_insert out, edge, target_middle (by omega : 0 < m)]
  ring

lemma target2 {m s : ℕ} (hs : 1 ≤ s) (hm : m = 3*s+2) :
    2 * (goal m : ℚ) = middle m s + 2 * w m s * 0 := by
  have lo : (m-1)/3+1 = s+1 := by omega
  have hi : 2*((m-1)/3)+1 = m-s-1 := by omega
  rw [target_cast, lo, hi, target_middle (by omega : 0 < m), mul_zero, add_zero]

end RainbowLayer

namespace RainbowLayer
open Finset
variable {m s : ℕ} {H : Finset (Patch m)}

lemma w_nn (m k : ℕ) : 0 ≤ w m k := by unfold w; positivity
lemma tail_nn (m s : ℕ) : 0 ≤ tailW m s := sum_nonneg fun i _ => w_nn m i
lemma dx_nn (H : Finset (Patch m)) (k : ℕ) : 0 ≤ density H k := by
  unfold density
  positivity

lemma dy_nn (H : Finset (Patch m)) {k : ℕ} (hk : k ≤ m) : 0 ≤ y H k := by
  have z : (0 : ℚ) < Nat.choose m k := by exact_mod_cast Nat.choose_pos hk
  have sub : H.filter (fun A => A.card = k) ⊆ powersetCard k (univ : Patch m) :=
    fun a ha => mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp ha).2⟩
  have e := card_le_card sub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at e
  unfold y density
  apply sub_nonneg.mpr
  rw [div_le_iff₀ z,one_mul]
  exact_mod_cast e

lemma zero_layer (h : Closed H) : density H 0 = 0 := by
  have z : H.filter (fun A => A.card = 0) = ∅ := by
    ext A
    simp only [mem_filter,card_eq_zero,notMem_empty,iff_false]
    rintro ⟨p,rfl⟩
    exact h.empty p
  unfold density
  rw [z,card_empty,Nat.cast_zero,zero_div]

lemma opposite (h : Closed H) {k : ℕ} (hk : k ≤ m) : density H (m-k) = density H k := by
  have e : (H.filter (fun A => A.card = m-k)).image (fun A => Aᶜ) =
      H.filter (fun A => A.card = k) := by
    ext A
    constructor
    · intro w
      obtain ⟨B,hb,rfl⟩ := mem_image.mp w
      obtain ⟨p,b⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(h.flip _).mp p,by rw [card_compl,Fintype.card_fin]; omega⟩
    intro w
    obtain ⟨p,b⟩ := mem_filter.mp w
    exact mem_image.mpr ⟨Aᶜ,mem_filter.mpr ⟨(h.flip _).mp p,
      by rw [card_compl,Fintype.card_fin,b]⟩,compl_compl A⟩
  unfold density
  rw [← e,card_image_of_injective _ compl_injective,Nat.choose_symm hk]

lemma mass (H : Finset (Patch m)) : (H.card : ℚ) =
    ∑ i ∈ range (m+1), w m i * density H i := by
  have hh : ∀ ⦃A⦄, A ∈ H → A.card ∈ range (m+1) := by
    intro A _
    have p := card_le_univ A
    rw [Fintype.card_fin] at p
    exact mem_range.mpr (by omega)
  have t := Finset.card_eq_sum_card_fiberwise (f := Finset.card) hh
  rw [t,Nat.cast_sum]
  refine sum_congr rfl ?_
  intro i hi
  have e : (Nat.choose m i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))).ne'
  unfold w density
  rw [mul_comm,div_mul_cancel₀ _ e]

/-- Both outer tails have the same size. Charge the entire middle interval,
including the middle layer just once when m is even. -/
lemma decompose (h : Closed H) (hs : 2*s < m) :
    (H.card : ℚ) = 2 * ((∑ i ∈ range s, w m i * density H i) + w m s * density H s) +
      middle m s - cost H s := by
  let f := fun k => w m k * density H k
  have swap : (∑ i ∈ Icc (m-s) m, f i) = ∑ i ∈ range (s+1), f i := by
    symm
    apply sum_nbij (fun i => m-i)
    · intro i hi
      simp only [mem_range] at hi
      exact mem_Icc.mpr (by omega)
    · intro i hi j hj e
      simp only [mem_coe,mem_range] at hi hj
      change m-i = m-j at e
      omega
    · intro i hi
      simp only [mem_coe,mem_Icc] at hi
      exact ⟨m-i,mem_range.mpr (by omega),show m-(m-i) = i by omega⟩
    intro i hi
    have l : i ≤ m := by have := mem_range.mp hi; omega
    change w m i * density H i = w m (m-i) * density H (m-i)
    rw [opposite h l]
    simp only [w,Nat.choose_symm l]
  have split : range (m+1) =
      range (s+1) ∪ Icc (s+1) (m-s-1) ∪ Icc (m-s) m := by
    ext i
    simp only [mem_range,mem_union,mem_Icc]
    omega
  have a : Disjoint (range (s+1)) (Icc (s+1) (m-s-1)) := by
    simp only [disjoint_left,mem_range,mem_Icc]
    omega
  have b : Disjoint (range (s+1) ∪ Icc (s+1) (m-s-1)) (Icc (m-s) m) := by
    simp only [disjoint_left,mem_range,mem_Icc,mem_union]
    omega
  have mid : (∑ i ∈ Icc (s+1) (m-s-1), f i) = middle m s - cost H s := by
    unfold middle cost
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold f y
    ring
  rw [mass,split]
  change (∑ i ∈ range (s+1) ∪ Icc (s+1) (m-s-1) ∪ Icc (m-s) m, f i) = _
  rw [sum_union b,sum_union a,swap,mid,sum_range_succ]
  unfold f
  ring

lemma wt_low {a b : ℕ} (ha : a ≤ b) (hb : b ≤ m/2) : w m a ≤ w m b := by
  unfold w
  apply Nat.cast_le.mpr
  induction b, ha using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma interior_weight {i : ℕ} (hi : i ∈ inside m s) : w m (s+2) ≤ w m i := by
  obtain ⟨a,b⟩ := mem_Icc.mp hi
  by_cases e : i ≤ m/2
  · exact wt_low a e
  have z := wt_low (m := m) (a := s+2) (b := m-i) (by omega) (by omega)
  simpa only [w,Nat.choose_symm (show i ≤ m by omega)] using z

lemma loss (h : Closed H) (hs : 2*s+3 ≤ m) :
    ∃ M : ℚ, 0 ≤ M ∧ (∀ i ∈ inside m s, y H i ≤ M) ∧
      2 * w m (s+1) * y H (s+1) + w m (s+2) * M ≤ cost H s := by
  let f := fun i => w m i * y H i
  have nn : ∀ i ∈ inside m s, 0 ≤ f i := by
    intro i hi
    have := mem_Icc.mp hi
    exact mul_nonneg (w_nn _ _) (dy_nn H (by omega))
  have cut : cost H s = 2 * w m (s+1) * y H (s+1) + ∑ i ∈ inside m s, f i := by
    have split : Icc (s+1) (m-s-1) = insert (s+1) (insert (m-s-1) (inside m s)) := by
      ext i
      simp only [inside,mem_Icc,mem_insert]
      omega
    have a : s+1 ∉ insert (m-s-1) (inside m s) := by
      simp only [mem_insert,inside,mem_Icc]
      omega
    have b : m-s-1 ∉ inside m s := by simp only [inside,mem_Icc]; omega
    have z : f (m-s-1) = f (s+1) := by
      have l : s+1 ≤ m := by omega
      unfold f y w
      rw [show m-s-1 = m-(s+1) by omega,opposite h l,Nat.choose_symm l]
    change (∑ i ∈ Icc (s+1) (m-s-1), f i) = _
    rw [split,sum_insert a,sum_insert b,z]
    unfold f
    ring
  rw [cut]
  by_cases z : (inside m s).Nonempty
  · obtain ⟨i,hi,maxi⟩ := exists_max_image (inside m s) (y H) z
    have yn : 0 ≤ y H i := by have := mem_Icc.mp hi; exact dy_nn H (by omega)
    exact ⟨_,yn,maxi,add_le_add le_rfl ((mul_le_mul_of_nonneg_right
      (interior_weight hi) yn).trans (single_le_sum nn hi))⟩
  rw [not_nonempty_iff_eq_empty.mp z]
  exact ⟨0,le_rfl,by simp,by simp⟩

end RainbowLayer

namespace RainbowLayer
open Finset
variable {m s : ℕ} {H : Finset (Patch m)}

lemma triple (h : Closed H) {i j k : ℕ} (size : i+j+k = m) :
    density H i ≤ y H j + y H k := by
  obtain ⟨A,_,a⟩ := exists_subset_card_eq
    (show i ≤ (univ : Patch m).card by rw [card_univ,Fintype.card_fin]; omega)
  obtain ⟨B,sub,b⟩ := exists_subset_card_eq
    (show j ≤ Aᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  have ab : Disjoint A B := disjoint_left.mpr fun _ w r => mem_compl.mp (sub r) w
  have c : (A ∪ B)ᶜ.card = k := by
    rw [card_compl,Fintype.card_fin,card_union_of_disjoint ab]
    omega
  have av := mean_le fun σ =>
    (arms H (((A ∪ B)ᶜ).image σ) (A.image σ) (B.image σ) (marked_ban h σ ab)).1
  rw [mean_plus,mean_plus,mean_const,single,c,single,a,single,b] at av
  unfold y
  linarith only [av]

lemma settle (h : Closed H) (hs : 1 ≤ s) (mid : 2*s < m) {b q : ℚ}
    (t : 2 * (goal m : ℚ) = middle m s + 2 * w m s * b)
    (small : ∀ i < s-1, density H i ≤ q)
    (pay : 2 * (tailW m s * q + w m (s-1) * density H (s-1) +
      w m s * (density H s - b)) ≤ cost H s) :
    H.card ≤ 2 * goal m := by
  have bound : (∑ i ∈ range (s-1), w m i * density H i) ≤ tailW m s * q := by
    unfold tailW
    rw [sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (small _ (mem_range.mp hi)) (w_nn m i)
  have eq : (∑ i ∈ range s, w m i * density H i) =
      (∑ i ∈ range (s-1), w m i * density H i) + w m (s-1) * density H (s-1) := by
    rw [← sum_range_succ,Nat.sub_add_cancel hs]
  suffices z : (H.card : ℚ) ≤ 2 * (goal m : ℚ) by exact_mod_cast z
  rw [decompose h mid,eq,t]
  linarith only [bound,pay]

lemma residue0 (h : Closed H) (hs : 3 ≤ s) (hm : m = 3*s) :
    H.card ≤ 2 * goal m := by
  obtain ⟨M,nn,high,spent⟩ := loss (s := s) h (by omega)
  have e := dy_nn H (k := s+1) (by omega)
  have lo (i) (hi : i < s-1) : density H i ≤ 2*y H (s+1) + M := by
    by_cases z : i = 0
    · rw [z,zero_layer h]
      linarith only [e,nn]
    have a := triple h (show i+(s+1)+(2*s-1-i) = m by omega)
    by_cases b : 2*s-1-i = s+1
    · rw [b] at a
      linarith only [a,nn]
    have k := high (2*s-1-i) (mem_Icc.mpr (by omega))
    linarith only [a,k,e]
  apply settle h (by omega) (by omega) (target0 (by omega) hm) lo
  obtain ⟨r,p,q⟩ := weight0 hs hm
  obtain ⟨xs,short⟩ := zero_joint (by omega) hm H h
  have pay := mul_le_mul_of_nonneg_left short (w_nn m (s-1))
  have save := mul_le_mul_of_nonneg_right r (show 0 ≤ 2-3*density H s by linarith only [xs])
  have left := mul_le_mul_of_nonneg_right p e
  have right := mul_le_mul_of_nonneg_right q nn
  unfold y at left spent
  unfold y
  linarith only [pay,save,left,right,spent]

lemma one_bound (h : Closed H) (hs : 1 ≤ s) (hm : m = 3*s+1) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ y H (s+1) ∧
      density H s - (s:ℚ)/m ≤ 3/2 * p ∧
      density H (s-1) + 2*p ≤ 2*y H (s+1) + 2*y H (s+2) := by
  obtain ⟨p,pos,le,top,short⟩ := rainbow_partition_joint_layers hs hm H h
  refine ⟨p,pos,le,?_,short⟩
  have good : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  apply le_of_mul_le_mul_left _ good
  rw [mul_sub,mul_div_cancel₀ _ good.ne']
  linarith only [top]

lemma residue1 (h : Closed H) (hs : 3 ≤ s) (hm : m = 3*s+1) :
    H.card ≤ 2 * goal m := by
  obtain ⟨M,nn,high,spent⟩ := loss (s := s) h (by omega)
  have e := dy_nn H (k := s+1) (by omega)
  have lo (i) (hi : i < s-1) : density H i ≤ y H (s+1) + M := by
    by_cases z : i = 0
    · rw [z,zero_layer h]
      exact add_nonneg e nn
    have a := triple h (show i+(s+1)+(2*s-i) = m by omega)
    exact a.trans (add_le_add le_rfl (high _ (mem_Icc.mpr (by omega))))
  apply settle h (by omega) (by omega) (target1 (by omega) hm) lo
  obtain ⟨r,d,q⟩ := weight1 hs hm
  obtain ⟨p,_,le,top,short⟩ := one_bound h (by omega) hm
  have loss2 := high (s+2) (mem_Icc.mpr (by omega))
  have cut : density H (s-1) ≤ 2*(y H (s+1)-p)+2*M := by linarith only [short,loss2]
  linarith only [mul_le_mul_of_nonneg_left top (w_nn m s),
    mul_le_mul_of_nonneg_left cut (w_nn m (s-1)),
    mul_le_mul_of_nonneg_right r (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_right d e,mul_le_mul_of_nonneg_right q nn,spent]

lemma residue2 (h : Closed H) (hs : 2 ≤ s) (hm : m = 3*s+2) :
    H.card ≤ 2 * goal m := by
  obtain ⟨M,nn,high,spent⟩ := loss (s := s) h (by omega)
  have e := dy_nn H (k := s+1) (by omega)
  have loss2 := high (s+2) (mem_Icc.mpr (by omega))
  have lo (i) (hi : i < s-1) : density H i ≤ 2*M := by
    by_cases z : i = 0
    · rw [z,zero_layer h]
      linarith only [nn]
    have a := triple h (show i+(s+2)+(2*s-i) = m by omega)
    rw [two_mul]
    exact a.trans (add_le_add loss2 (high _ (mem_Icc.mpr (by omega))))
  apply settle h (by omega) (by omega) (target2 (by omega) hm) lo
  obtain ⟨r,d,q⟩ := weight2 hs hm
  obtain ⟨top,short⟩ := two_joint (by omega) hm H h
  have le : density H s ≤ 2*y H (s+1) := top
  have cut : density H (s-1) ≤ 2*y H (s+1) - density H s + 2*M := by
    unfold y at loss2 ⊢
    linarith only [short,loss2]
  linarith only [mul_le_mul_of_nonneg_left cut (w_nn m (s-1)),
    mul_le_mul_of_nonneg_right r (sub_nonneg.mpr le),
    mul_le_mul_of_nonneg_right d e,mul_le_mul_of_nonneg_right q nn,spent]

end RainbowLayer

namespace RainbowLayer
open Finset
variable {m : ℕ} {H : Finset (Patch m)}

lemma singleton_bound (h : Closed H) (x : Fin m) (hx : {x} ∈ H) : H.card ≤ 2^(m-1) := by
  have sub : Set.MapsTo (fun A : Patch m => A.erase x) (H : Set (Patch m))
      ((univ.erase x).powerset : Set (Patch m)) := by
    intro A _
    exact mem_powerset.mpr (erase_subset_erase _ (subset_univ A))
  have unique : Set.InjOn (fun A : Patch m => A.erase x) (H : Set (Patch m)) := by
    intro A ha B hb e
    change A.erase x = B.erase x at e
    have conflict (A B : Patch m) (ha : A ∈ H) (hb : B ∈ H)
        (e : A.erase x = B.erase x) (a : x ∈ A) (b : x ∉ B) : False := by
      have u : {x} ∪ B = A := by
        rw [erase_eq_of_notMem b] at e
        rw [← e,singleton_union,insert_erase a]
      exact h.ban _ _ (disjoint_singleton_left.mpr b) hx hb (u.symm ▸ ha)
    by_cases a : x ∈ A <;> by_cases b : x ∈ B
    · exact (insert_erase a).symm.trans ((congrArg (insert x) e).trans (insert_erase b))
    · exact (conflict A B ha hb e a b).elim
    · exact (conflict B A hb ha e.symm b a).elim
    rwa [erase_eq_of_notMem a,erase_eq_of_notMem b] at e
  have bound := card_le_card_of_injOn _ sub unique
  rwa [card_powerset,card_erase_of_mem (mem_univ x),card_univ,Fintype.card_fin] at bound

lemma no_one (absent : ¬ ∃ x : Fin m, {x} ∈ H) : density H 1 = 0 := by
  have e : H.filter (fun A => A.card = 1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro A ha
    obtain ⟨a,b⟩ := mem_filter.mp ha
    obtain ⟨x,rfl⟩ := card_eq_one.mp b
    exact absent ⟨x,a⟩
  simp [density,e]

lemma tiny (h : Closed H) (low : 2 ≤ m) (small : m ≤ 5) (one : density H 1 = 0) :
    H.card ≤ 2 * goal m := by
  let cnt (n : ℕ) := ∑ i ∈ range (n+1), if i ≤ 1 ∨ n-i ≤ 1 then 0 else Nat.choose n i
  have c : cnt m ≤ 2 * goal m := by
    interval_cases m <;> decide +kernel
  suffices (H.card : ℚ) ≤ (cnt m : ℚ) by exact (Nat.cast_le.mp this).trans c
  rw [mass]
  unfold cnt
  rw [Nat.cast_sum]
  apply sum_le_sum
  intro i hi
  have le : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  have q (k : ℕ) (l : k ≤ 1) : density H k = 0 := by
    interval_cases k
    · exact zero_layer h
    exact one
  split
  · rename_i e
    have z : density H i = 0 := by
      rcases e with l|l
      · exact q _ l
      exact (opposite h le).symm.trans (q _ l)
    simp [z]
  have e := dy_nn H le
  unfold y at e
  simpa only [mul_one,w] using mul_le_mul_of_nonneg_left (show density H i ≤ 1 by linarith) (w_nn m i)

lemma size_six {H : Finset (Patch 6)} (h : Closed H) (one : density H 1 = 0) :
    H.card ≤ 2 * goal 6 := by
  have z := zero_layer h
  have xs := (zero_joint (s := 2) (by decide) rfl H h).1
  apply settle (s := 2) (q := 0) h (by decide) (by decide) (target0 (by decide) rfl)
  · intro i hi
    rw [show i = 0 by omega,z]
  have nn : 0 ≤ cost H 2 := by
    apply sum_nonneg
    intro i hi
    have := mem_Icc.mp hi
    exact mul_nonneg (w_nn _ _) (dy_nn H (by omega))
  rw [show 2-1 = (1:ℕ) by rfl,one,mul_zero,mul_zero,zero_add,zero_add]
  exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
    (mul_nonpos_of_nonneg_of_nonpos (w_nn _ _) (by linarith only [xs]))) nn

lemma size_seven {H : Finset (Patch 7)} (h : Closed H) (one : density H 1 = 0) :
    H.card ≤ 2 * goal 7 := by
  have z := zero_layer h
  obtain ⟨p,_,le,top,_⟩ := one_bound (s := 2) h (by decide) rfl
  obtain ⟨M,nn,_,paid⟩ := loss (s := 2) h (by decide)
  have keep := mul_nonneg (w_nn 7 4) nn
  have e := dy_nn H (k := 3) (by decide)
  apply settle (s := 2) (q := 0) h (by decide) (by decide) (target1 (by decide) rfl)
  · intro i hi
    rw [show i = 0 by omega,z]
  rw [show 2-1 = (1:ℕ) by rfl,one,mul_zero,mul_zero,zero_add,zero_add]
  norm_num [w,Nat.choose] at top le keep paid ⊢
  linarith only [le,top,e,keep,paid]

lemma little (h : Closed H) (low : 2 ≤ m) (sm : m ≤ 7) : H.card ≤ 2 * goal m := by
  by_cases a : ∃ x : Fin m, {x} ∈ H
  · obtain ⟨x,hx⟩ := a
    apply (singleton_bound h x hx).trans
    interval_cases m <;> decide +kernel
  have one := no_one a
  by_cases b : m ≤ 5
  · exact tiny h low b one
  rcases (show m = 6 ∨ m = 7 by omega) with rfl|rfl
  · exact size_six h one
  exact size_seven h one

end RainbowLayer

open RainbowLayer in
theorem rainbow_partition_closed_bound {m : ℕ} (hm : 2 ≤ m) (H : Finset (Patch m)) (h : Closed H) :
    H.card ≤ 2 * RainbowLayer.goal m := by
  by_cases a : m ≤ 7
  · exact little h hm a
  let s := m/3
  have cases : m = 3*s ∨ m = 3*s+1 ∨ m = 3*s+2 := by unfold s; omega
  rcases cases with e|e|e
  · exact residue0 h (by omega) e
  · exact residue1 h (by omega) e
  exact residue2 h (by omega) e
