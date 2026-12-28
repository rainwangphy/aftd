import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsHalfWinnersImproved
import AFTD.Kb.GameTheoryEconomics.MmsLossDiscountBound
import AFTD.Kb.GameTheoryEconomics.MmsQuadraticClassPacking
import AFTD.Kb.GameTheoryEconomics.MinimaxMinimax
import AFTD.Kb.GameTheoryEconomics.MmsShareBlocks
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.MaximinShare
import AFTD.Kb.GameTheoryEconomics.BundleOf
import AFTD.Kb.GameTheoryEconomics.MmsCutBlocks
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# mms_half_winners_thirty_one_sixtieths

Topic: fair_division   Node: cfab4b7921b4

Provenance: original. Related work: IN-3127, OP-4106. Refines mms_half_winners_improved (195/388) and exceeds the 51/100 consequence of universal_half_bundle_rate_fifty_one_percent. Compare arXiv:2612.31277, Lemma 3.1 and Appendix A. See state/campaigns/subadditive_half_mms_two_fold/loss.md.

For all natural numbers n and m with n positive, suppose each of n agents has a normalized monotone subadditive real valuation on subsets of the m goods. There is a complete allocation such that 60 times the number of agents receiving at least half of their own n-way maximin share is at least 31 times n.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500

set_option maxHeartbeats 1700000
set_option maxRecDepth 3000
namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

def latePay (W : Finset α → Prop) (T l : ℝ) (n : ℕ) (x y : Bid α L) : ℝ :=
  l * cost x - ind (W (takeSet x y)) -
    min T (l * cost x) / (4+T) * ind (¬ W (takeSet x y)) - l * cost y / n

variable (W : Fin n → Finset α → Prop)

def creditT (T l : ℝ) (x : Fin n → Bid α L) (i j : Fin n) : ℝ :=
  if j = i ∨ j ∈ still W x i then 0 else min T (l * cost (x j))

def lateWins (A : Finset (Fin n)) (x : Fin n → Bid α L) : ℝ :=
  ∑ j, ind (W j (gets W A x j))

def lateRefund (T l : ℝ) (A : Finset (Fin n)) (x : Fin n → Bid α L) : ℝ :=
  ∑ j, min T (l * cost (x j)) * ind (¬ W j (gets W A x j))

lemma late_full (x : Fin n → Bid α L) (j : Fin n) :
    gets W univ x j = board x univ j := by
  have e : table W univ x j = univ.erase j := by ext k; simp [table]
  rw [gets,against,e,board]

lemma late_count {K : ℝ} (cap : AtMost W K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) : lateWins W A x ≤ K := by
  have one (i : Fin n) : ind (W i (gets W A x i)) + ind (¬ W i (gets W A x i)) = 1 := by
    by_cases h : W i (gets W A x i) <;> simp [ind,h]
  have tot : lateWins W A x + (∑ i, ind (¬ W i (gets W A x i))) = n := by
    unfold lateWins
    rw [← sum_add_distrib]
    simp [one]
  linarith only [tot,count W cap mono A x]

lemma late_mono (mono : ∀ i S T, S ⊆ T → W i S → W i T)
    (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n) :
    W i (gets W univ x i) → W i (gets W A x i) := by
  rw [late_full]
  refine mono i _ _ ?_
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
  change (table W A x i).sup (fun k => x k e) ≤ (univ.erase i).sup (fun k => x k e)
  apply Finset.sup_le
  intro j hj
  exact le_sup (f:=fun k => x k e) (mem_filter.mp hj).1

lemma late_test (A : Finset (Fin n)) (x : Fin n → Bid α L) (i : Fin n)
    (T : ℝ) {l : ℝ} (hl : 0 < l) :
    l * cost (against W A x i) + l * cost (x i) +
        (if i ∈ Aᶜ then ∑ j ∈ A, creditT W T l x i j else 0) ≤ ∑ j, l * cost (x j) := by
  let B := table W A x i
  have upper : cost (against W A x i) ≤ ∑ j ∈ B, cost (x j) := by
    unfold cost
    rw [sum_comm (s:=B)]
    refine sum_le_sum fun e _ => ?_
    have p : (B.sup fun j => x j e).val ≤ ∑ j ∈ B, (x j e).val := by
      by_cases h : B.Nonempty
      · obtain ⟨j,hj,eq⟩ := exists_mem_eq_sup B h (fun j => x j e)
        rw [eq]
        exact single_le_sum (f:=fun j => (x j e).val) (fun _ _ => Nat.zero_le _) hj
      rw [not_nonempty_iff_eq_empty.mp h, sup_empty, sum_empty]
      exact le_rfl
    change ((B.sup fun j => x j e).val : ℝ) ≤ _
    exact_mod_cast p
  have u : l * cost (against W A x i) ≤ ∑ j, if j ∈ B then l * cost (x j) else 0 := by
    simpa [← sum_filter, ← mul_sum] using mul_le_mul_of_nonneg_left upper hl.le
  refine le_trans (add_le_add (add_le_add u le_rfl) le_rfl) ?_
  rw [show l * cost (x i) = ∑ j, if j = i then l * cost (x j) else 0 by simp,
    show (if i ∈ Aᶜ then ∑ j ∈ A, creditT W T l x i j else 0) =
      ∑ j, if i ∈ Aᶜ ∧ j ∈ A then creditT W T l x i j else 0 by
      by_cases hi : i ∈ Aᶜ <;> simp [hi],
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have nn := mul_nonneg hl.le (cost_nonneg (x j))
  by_cases e : j = i
  · subst j
    simp [B,table]
  by_cases h : i ∈ Aᶜ ∧ j ∈ A
  · have ni := mem_compl.mp h.1
    by_cases ha : j ∈ still W x i
    · simp [B,table,creditT,e,ni,h.2,ha]
    · simpa [B,table,creditT,e,ni,h.2,ha] using (min_le_right T (l * cost (x j)))
  simp only [if_neg h, if_neg e,add_zero]
  split <;> first | exact nn | exact le_rfl

lemma late_row (x : Fin n → Bid α L) (i : Fin n) {T l : ℝ}
    (hT : 0 < T) (hl : 0 < l) {K : ℝ} (cap : AtMost W K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    lateRefund W T l univ x + T * lateWins W univ x ≤
      (∑ j, creditT W T l x i j) + l * cost (x i) + T * K +
        T * ind (W i (gets W univ x i)) := by
  have bound : ((still W x i).card : ℝ) ≤ K := by
    refine cap _ (board x (univ.erase i)) (fun _ h => (mem_filter.mp h).2) ?_
    exact fun _ h _ h' => boards x _ (mem_filter.mp h).1 (mem_filter.mp h').1
  have present (j : Fin n) (ne : j ≠ i) (ok : W j (gets W univ x j)) :
      j ∈ still W x i := by
    rw [late_full] at ok
    refine mem_filter.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩, mono j _ _ ?_ ok⟩
    intro e he
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_lt ?_ (mem_filter.mp he).2⟩
    apply Finset.sup_le
    intro k hk
    exact le_sup (f:=fun t => x t e) (mem_erase.mpr ⟨ne_of_mem_erase hk,mem_univ _⟩)
  have row : lateRefund W T l univ x + T * lateWins W univ x ≤
      (∑ j, creditT W T l x i j) +
      (l * cost (x i) + T * ind (W i (gets W univ x i))) +
      ((still W x i).card : ℝ) * T := by
    unfold lateRefund lateWins
    rw [mul_sum,
      show l * cost (x i) + T * ind (W i (gets W univ x i)) =
        ∑ j, if j = i then l * cost (x j) + T * ind (W j (gets W univ x j)) else 0 by simp,
      show ((still W x i).card : ℝ) * T =
        ∑ j, if j ∈ still W x i then T else 0 by simp,
      ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    by_cases e : j = i
    · subst j
      have out : i ∉ still W x i := by simp [still]
      by_cases h : W i (gets W univ x i)
      · simpa [creditT,out,ind,h] using (show T ≤ l * cost (x i) + T from
          le_add_of_nonneg_left (mul_nonneg hl.le (cost_nonneg _)))
      · simpa [creditT,out,ind,h] using (min_le_right T (l * cost (x i)))
    by_cases h : W j (gets W univ x j)
    · simp [creditT,e,present j e h,ind,h]
    by_cases st : j ∈ still W x i
    · simpa [creditT,e,st,ind,h] using (min_le_left T (l * cost (x j)))
    simp [creditT,e,st,ind,h]
  linarith only [row,mul_le_mul_of_nonneg_right bound hT.le]

lemma late_sum (A : Finset (Fin n)) (x : Fin n → Bid α L) (T l : ℝ) :
    (∑ i, latePay (W i) T l n (x i) (against W A x i)) =
      (∑ i, l * cost (x i)) - lateWins W A x - lateRefund W T l A x / (4+T) -
        (∑ i, l * cost (against W A x i)) / n := by
  simp only [latePay,lateWins,lateRefund,gets,sum_sub_distrib,div_mul_eq_mul_div,← sum_div]

lemma late_arith {T N K C U V R S P Q X Z : ℝ} (hT : 0 < T) (hN : 0 < N)
    (hP : P + C ≤ N * C) (hQ : Q + C + X ≤ N * C)
    (hR : N * (R + T * U) ≤ Z + C + N * (T * K) + T * U)
    (hS : S ≤ R) (hV : V ≤ K) :
    -K + ((3+T)*C - T*U)/(N*(4+T)) ≤
      T/(4+T)*(C-U-R/(4+T)-P/N) + 4/(4+T)*(C-V-S/(4+T)-Q/N) -
      4/(4+T)/N*X + 1/(4+T)/N*Z := by
  have den : 0 < N*(4+T) := by positivity
  have frac : 0 < 4+T := by positivity
  have r : 4/(4+T)*(C-V-R/(4+T)-Q/N) ≤ 4/(4+T)*(C-V-S/(4+T)-Q/N) :=
    mul_le_mul_of_nonneg_left (sub_le_sub
      (sub_le_sub le_rfl (div_le_div_of_nonneg_right hS frac.le)) le_rfl) (by positivity)
  calc
    _ ≤ (T*(N*C-N*U-P) + 4*(N*C-N*V-Q) - N*R - 4*X + Z) / (N*(4+T)) := by
      rw [le_div_iff₀ den, add_mul, div_mul_cancel₀ _ den.ne']
      linarith only [mul_le_mul_of_nonneg_left hP hT.le,hQ,hR,
        mul_le_mul_of_nonneg_left hV hN.le]
    _ = T/(4+T)*(C-U-R/(4+T)-P/N) + 4/(4+T)*(C-V-R/(4+T)-Q/N) -
        4/(4+T)/N*X + 1/(4+T)/N*Z := by field_simp; ring
    _ ≤ _ := add_le_add (sub_le_sub (add_le_add le_rfl r) le_rfl) le_rfl

lemma late_tally_cost (A : Finset (Fin n)) (x : Fin n → Bid α L) {T l : ℝ}
    (hT : 0 < T) (hl : 0 < l) (hn : 0 < n) {K : ℝ} (cap : AtMost W K)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) :
    -K + ((3+T)*(∑ i, l * cost (x i)) - T * lateWins W univ x)/((n:ℝ)*(4+T)) ≤
      (∑ i, (T/(4+T)*latePay (W i) T l n (x i) (against W univ x i) +
        4/(4+T)*latePay (W i) T l n (x i) (against W A x i))) -
      (4/(4+T)/n)*(∑ i ∈ Aᶜ, ∑ j ∈ A, creditT W T l x i j) +
      (1/(4+T)/n)*(∑ i, ∑ j, creditT W T l x i j) := by
  have tests := sum_le_sum (s:=univ) (fun i _ => late_test W A x i T hl)
  have full := sum_le_sum (s:=univ) (fun i _ => late_test W univ x i T hl)
  have rows := sum_le_sum (s:=univ) (fun i _ => late_row W x i hT hl cap mono)
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tests
  simp only [compl_univ, notMem_empty, if_false,add_zero,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at full
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at rows
  rw [show (∑ i, T * ind (W i (gets W univ x i))) = T * lateWins W univ x by
    unfold lateWins; rw [mul_sum]] at rows
  have refund : lateRefund W T l A x ≤ lateRefund W T l univ x :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (ind_le (mt (late_mono W mono A x i))) (le_min hT.le (mul_nonneg hl.le (cost_nonneg _)))
  conv_rhs => rw [sum_add_distrib,← mul_sum,← mul_sum,late_sum,late_sum]
  refine late_arith hT (show (0:ℝ) < n by positivity) full tests ?_ refund (late_count W cap mono A x)
  linarith only [rows]

end
end MmsReoffer


namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section
variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

lemma adjust {a f c g d r ε : ℝ} (h : a - f ≤ d) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hr : r ≤ 1) (hc : r*g ≤ c+ε) (he : 0 ≤ ε) (hf : 0 ≤ f) (hf1 : f ≤ 1) :
    1 - f - c + min (3/5) c / (23/5) * f ≤
    1 - a - r*g + min (3/5) g / (23/5) * a + d + ε := by
  have h0 : 0 ≤ min (3/5) g := le_min (by norm_num) hg
  have h1 := min_le_left (3/5:ℝ) g
  have x : (a-f) ≤ d + min (3/5) g / (23/5)*(a-f) := by
    rcases le_total 0 (a-f) with f0|f0
    · linarith only [h,mul_nonneg h0 f0]
    linarith only [hd,f0,mul_le_mul_of_nonpos_right h1 f0]
  rcases le_total c g with cg|cg
  · linarith only [x,hc,mul_le_mul_of_nonneg_right (min_le_min (le_refl (3/5:ℝ)) cg) hf]
  have e : min (3/5) c - min (3/5) g ≤ c - g := by
    rw [min_def,min_def]
    split_ifs <;> linarith
  linarith only [x,he,mul_le_mul_of_nonneg_right hr hg,cg,
    mul_le_mul_of_nonneg_right e hf,mul_le_mul_of_nonneg_left hf1 (sub_nonneg.mpr cg)]

def netPay (W : Finset α → Prop) (l : ℝ) (n : ℕ) (a z : Bid α L) :=
  latePay W (3/5) l n a z - (1/(2*(n:ℝ)))*(l*cost a)

lemma adjust_bid {W : Finset α → Prop} (mono : ∀ S T, S ⊆ T → W S → W T)
    (C : Finset α) {l : ℝ} (hl : 0 < l) (hL : 1 ≤ l / n * L)
    (x y z : Bid α L) (c : ℝ)
    (hc : (1 - 1/(2*(n:ℝ))) * (l * cost (bidOn C x y)) ≤ c + l * Fintype.card α) :
    let f := fail W C x y (small l n z)
    1 - f - c + min (3/5) c / (23/5) * f ≤
      -netPay W l n (bidOn C x y) z - l / n * cost (small l n z) + l * Fintype.card α := by
  intro f
  let a := bidOn C x y
  let A := ind (¬W (takeSet a z))
  have lo := compare mono C hl hL x y z
  change A + fee (l * cost a) - l / n * cost z ≤ f + fee (l * cost a) -
    l / n * cost (small l n z) at lo
  have hd : 0 ≤ l / n * cost z - l / n * cost (small l n z) := by
    unfold small
    split
    · exact sub_nonneg.mpr le_rfl
    simp only [show cost (0 : Bid α L) = 0 by simp [cost],mul_zero,sub_zero]
    exact mul_nonneg (by positivity) (cost_nonneg _)
  have flip : ind (W (takeSet a z)) = 1-A := by
    unfold A ind
    split_ifs <;> norm_num
  have b := adjust (a:=A) (f:=f) (by linarith only [lo]) hd (mul_nonneg hl.le (cost_nonneg a))
    (sub_le_self _ (by positivity)) hc (by positivity) (ind_nonneg _)
    (by unfold f fail ind; split <;> norm_num)
  unfold netPay latePay
  change _ ≤ -(l * cost a - ind (W (takeSet a z)) -
    min (3/5) (l * cost a) / (4+3/5) * A - l * cost z / n -
    (1/(2*(n:ℝ)))*(l*cost a)) - l / n * cost (small l n z) + l * Fintype.card α
  rw [flip,show (4+3/5:ℝ) = 23/5 by norm_num]
  linear_combination b


lemma scaled_outcome (α M V : ℝ) (ha : 0 ≤ α) (ha' : α ≤ 1/2)
    (hs : 31/60 ≤ V + (1-α)*M)
    (hd : 2/3 ≤ V + 2*((1-α)*M)) :
    31/60 + (3/20)*α ≤ V + M := by
  by_cases small : M < 3/20
  · linarith only [hd,small,ha,
      mul_nonneg (show 0 ≤ 1-2*α by linarith only [ha']) (show 0 ≤ 3/20-M by linarith only [small])]
  linarith only [hs,mul_nonneg ha (sub_nonneg.mpr (le_of_not_gt small))]

lemma late_strategy {l : ℝ} (hl : 0 < l) (hn : 0 < n) (hL : 1 ≤ l / n * L)
    {W : Finset α → Prop} {C : Fin n → Finset α}
    (mono : ∀ S T, S ⊆ T → W S → W T)
    (dis : Pairwise fun i j => Disjoint (C i) (C j))
    (cut : ∀ j S, W (C j ∩ S) ∨ W (C j \ S)) :
    ∃ p : Bid α L → ℝ, (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1 ∧
      ∀ y, ∑ a, p a * netPay W l n a y ≤ l*Fintype.card α - 31/60 - (3/40)/(n:ℝ) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨p,q,v,p0,p1,q0,q1,hp,hq⟩ := Minimax.minimax
    (fun x y : Bid α L => -netPay W l n x y)
  refine ⟨p,p0,p1,fun y => ?_⟩
  have lo := hp y
  simp only [mul_neg,sum_neg_distrib] at lo
  let s := small (L:=L) (α:=α) l n
  let P (j : Fin n) := ∑ z, q z * (l * priceOn (C j) (s z))
  obtain ⟨i,_,hi⟩ := exists_min_image univ P univ_nonempty
  have pc : P i ≤ ∑ z, q z * (l / n * cost (s z)) := by
    have h : (n:ℝ) * P i ≤ ∑ z, q z * (l * cost (s z)) := calc
      _ = ∑ _ : Fin n, P i := by simp
      _ ≤ ∑ j, P j := sum_le_sum hi
      _ ≤ _ := by
        unfold P
        rw [sum_comm]
        refine sum_le_sum fun z _ => ?_
        rw [← mul_sum, ← mul_sum]
        apply mul_le_mul_of_nonneg_left _ (q0 z)
        apply mul_le_mul_of_nonneg_left _ hl.le
        unfold priceOn
        rw [← sum_biUnion (fun i _ j _ hij => dis hij)]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun e _ _ => by positivity
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    conv_rhs => rw [mul_sum]
    refine h.trans (le_of_eq (sum_congr rfl fun z _ => ?_))
    field_simp
  let M := ∑ z, q z * (l / n * cost (s z))
  let h := 1/(2*(n:ℝ))
  let r := 1 - h
  let c (a : Bid α L) := r * (l * priceOn (C i) (s a))
  let f (a b z : Bid α L) := fail W (C i) (s a) (s b) (s z)
  let E := l * Fintype.card α
  let S := v - M + E
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have nz : 0 < (n:ℝ) := by positivity
  have hp' : 0 ≤ h := by unfold h; positivity
  have ht : h ≤ 1/2 := by
    unfold h
    gcongr
    linarith only [hn']
  have rp : 0 ≤ r := by unfold r; linarith only [ht]
  have rl : r ≤ 1 := sub_le_self _ hp'
  have ep : 0 ≤ E := by unfold E; positivity
  have c0 (a) : 0 ≤ c a := mul_nonneg rp (mul_nonneg hl.le
    (sum_nonneg fun _ _ => by positivity))
  have sp : 0 ≤ S := by
    have hzero : M ≤ v := by
      refine le_trans ?_ (hq 0)
      refine sum_le_sum fun z _ => ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (q0 z)
      have ww := ind_nonneg (W (takeSet (0 : Bid α L) z))
      have sm : cost (s z) ≤ cost z := by
        unfold s small
        split
        · exact le_rfl
        simpa [cost] using cost_nonneg z
      simp only [netPay,latePay,show cost (0 : Bid α L) = 0 from by simp [cost],
        mul_zero,min_eq_right (show (0:ℝ) ≤ 3/5 by norm_num),zero_div,zero_mul]
      rw [div_mul_eq_mul_div]
      linarith only [ww,div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left sm hl.le) nz.le]
    exact add_nonneg (sub_nonneg.mpr hzero) ep
  have cmp (a b : Bid α L) (d : ℝ) (bd : r * (l * cost (bidOn (C i) (s a) (s b))) ≤ d+E) :
      1 - (∑ z,q z * f a b z) - d + min (3/5) d / (23/5) * (∑ z,q z * f a b z) ≤ S := by
    let x := bidOn (C i) (s a) (s b)
    have t : (∑ z,q z * (1 - f a b z - d + min (3/5) d / (23/5) * f a b z)) ≤
        ∑ z,q z * (-netPay W l n x z - l / n * cost (s z) + E) :=
      sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
        (adjust_bid mono (C i) hl hL (s a) (s b) z d bd) (q0 z)
    have u := hq x
    simp only [mul_comm _ (q _)] at u
    have eq (z) : q z * (min (3/5) d / (23/5) * f a b z) =
        min (3/5) d / (23/5) * (q z * f a b z) := mul_left_comm _ _ _
    simp only [mul_add,mul_sub,mul_one,eq,sum_add_distrib,sum_sub_distrib] at t
    rw [q1,← sum_mul,q1,one_mul,← mul_sum,← sum_mul,q1,one_mul] at t
    exact t.trans (add_le_add (sub_le_sub u le_rfl) le_rfl)

  have single (a) : 1 - (∑ z,q z * f a a z) - c a +
      min (3/5) (c a) / (23/5) * (∑ z,q z * f a a z) ≤ S := by
    apply cmp
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_bound (C i) (s a) (s a)).2 hl.le) rp
    unfold c
    unfold E at *
    linarith only [t,mul_le_mul_of_nonneg_right rl ep]
  have dbl (a b) : 1 - (∑ z,q z * f a b z) - c a - c b ≤ S := by
    have t := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (price_bound (C i) (s a) (s b)).1 hl.le) rp
    have bd : r*(l * cost (bidOn (C i) (s a) (s b))) ≤ c a + c b + E := by
      unfold c
      unfold E at *
      linarith only [t,mul_le_mul_of_nonneg_right rl ep]
    have g := cmp a b _ bd
    have d := mul_nonneg (div_nonneg (le_min (show (0:ℝ) ≤ 3/5 by norm_num)
      (add_nonneg (c0 a) (c0 b))) (show (0:ℝ) ≤ 23/5 by norm_num))
      (show 0 ≤ ∑ z,q z * f a b z from sum_nonneg fun z _ => mul_nonneg (q0 _) (ind_nonneg _))
    linarith only [d,g]
  have le (x z y) : f x z y ≤ f x x y := by
    apply ind_le
    intro h hw
    refine h (mono _ _ ?_ hw)
    intro e he
    obtain ⟨a,b⟩ := mem_filter.mp he
    rw [max_self] at b
    exact mem_filter.mpr ⟨a,b.trans (le_max_left _ _)⟩
  have le' (x z y) : f x z y ≤ f z z y := by
    rw [show f x z y = f z x y from swap_fail W _ (s z) (s x) (s y)]
    exact le _ _ _
  obtain ⟨hs,hd⟩ := mms_loss_discount_bound q c q0 q1 c0 f
    (fun x y => loss_pair mono (cut i) (s x) (s x) (s y) (s y)) le
    (fun x y z => loss_three mono (cut i) (s x) (s y) (s z))
    (fun x y z => by unfold f fail ind; split <;> simp) le' S sp single dbl
  have mean : (∑ a,q a*c a) ≤ r*M := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left pc rp)
    unfold P c
    simp only [mul_sum,mul_left_comm]
  have v0 := scaled_outcome h M S hp' ht (hs.trans (add_le_add le_rfl mean))
    (hd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left mean (by norm_num))))
  have eq : 3/20*h = 3/40/(n:ℝ) := by unfold h; field_simp; ring
  unfold S E at v0
  linarith only [lo,v0,eq]

end
end MmsReoffer

namespace MmsReoffer
open Finset MmsBids
open scoped Classical
noncomputable section

lemma late_global_step {N K C U P Q X Z : ℝ} (hn : 0 < N) (hc : 0 ≤ C) (hu : U ≤ K)
    (h : -K + ((3+3/5)*C - (3/5)*U)/(N*(4+3/5)) ≤
      (3/5)/(4+3/5)*P + 4/(4+3/5)*Q - (4/(4+3/5)/N)*X + (1/(4+3/5)/N)*Z) :
    -K - 3*K/(23*N) ≤
      3/23 * (P - (1/(2*N))*C) + 20/23 * (Q - (1/(2*N))*C) +
      20/(23*N) * (Z/4 - X) := by
  norm_num at h
  field_simp at h ⊢
  linarith only [h,hc,hu]

variable {α : Type} [Fintype α] [DecidableEq α] {n L : ℕ}

set_option maxHeartbeats 1500000 in
lemma late_global (W : Fin n → Finset α → Prop) {K : ℝ} (cap : AtMost W K) (hn : 0 < n)
    (mono : ∀ i S T, S ⊆ T → W i S → W i T) {l : ℝ} (hl : 0 < l)
    (p : Fin n → Bid α L → ℝ) (p0 : ∀ i x, 0 ≤ p i x) (p1 : ∀ i, ∑ x, p i x = 1)
    (hp : ∀ i y, ∑ x, p i x * (latePay (W i) (3/5) l n x y -
      (1/(2*(n:ℝ)))*(l*cost x)) ≤ l*Fintype.card α - 31/60 - (3/40)/(n:ℝ)) :
    -K - 3*K/(23*(n:ℝ)) ≤ (n:ℝ)*(l*Fintype.card α - 31/60 - (3/40)/(n:ℝ)) := by
  let w (x : Fin n → Bid α L) := ∏ i, p i (x i)
  have w0 (x : Fin n → Bid α L) : 0 ≤ w x := prod_nonneg fun i _ => p0 i _
  have w1 : ∑ x, w x = 1 := mass p p1
  obtain ⟨A,hA⟩ := choose_color w (creditT W (3/5) l) (fun x i => by simp [creditT])
  let Z (x : Fin n → Bid α L) := ∑ i, ∑ j, creditT W (3/5) l x i j
  let H (x : Fin n → Bid α L) := ∑ i ∈ Aᶜ, ∑ j ∈ A, creditT W (3/5) l x i j
  have cross : (∑ x, w x * (Z x / 4 - H x)) ≤ 0 := by
    simp only [mul_sub,sum_sub_distrib]
    exact sub_nonpos.mpr hA
  let V := l*Fintype.card α - 31/60 - (3/40)/(n:ℝ)
  let R (B : Finset (Fin n)) (x : Fin n → Bid α L) :=
    ∑ i, (latePay (W i) (3/5) l n (x i) (against W B x i) -
      (1/(2*(n:ℝ)))*(l*cost (x i)))
  have upper (B : Finset (Fin n)) : (∑ x, w x * R B x) ≤ n * V := by
    have test (i : Fin n) : (∑ x, w x * (latePay (W i) (3/5) l n (x i) (against W B x i) -
        (1/(2*(n:ℝ)))*(l*cost (x i)))) ≤ V := by
      apply resample p p0 p1 i (fun x => latePay (W i) (3/5) l n (x i) (against W B x i) -
        (1/(2*(n:ℝ)))*(l*cost (x i)))
      intro x
      simp only [Function.update_self,stable]
      exact hp i _
    unfold R
    simp only [mul_sum]
    rw [sum_comm]
    simpa using (sum_le_sum (s:=univ) (fun i _ => test i))
  have hn' : (0:ℝ) < n := by positivity
  have lower (x : Fin n → Bid α L) :
      -K - 3*K/(23*(n:ℝ)) ≤
        3/23 * R univ x + 20/23 * R A x + 20/(23*(n:ℝ)) * (Z x / 4 - H x) := by
    let F (B : Finset (Fin n)) (i : Fin n) :=
      latePay (W i) (3/5) l n (x i) (against W B x i)
    let C := ∑ i, l * cost (x i)
    have cn : 0 ≤ C := sum_nonneg fun i _ => mul_nonneg hl.le (cost_nonneg _)
    have net (B : Finset (Fin n)) :
        R B x = (∑ i, F B i) - (1/(2*(n:ℝ)))*C := by
      unfold R C F
      rw [sum_sub_distrib,← mul_sum]
    have blend : (∑ i, ((3/5)/(4+3/5) * F univ i + 4/(4+3/5) * F A i)) =
        (3/5)/(4+3/5) * (∑ i, F univ i) + 4/(4+3/5) * (∑ i, F A i) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    have h := late_tally_cost W A x (show (0:ℝ) < 3/5 by norm_num) hl hn cap mono
    rw [net,net]
    refine late_global_step hn' cn (late_count W cap mono univ x) ?_
    rw [← blend]
    exact h
  have scale (t : ℝ) (g : (Fin n → Bid α L) → ℝ) :
      (∑ x, w x * (t * g x)) = t * ∑ x, w x * g x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => mul_left_comm _ _ _
  have lo := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left (lower x) (w0 x)
  rw [← sum_mul,w1,one_mul] at lo
  simp only [mul_add,sum_add_distrib] at lo
  rw [scale (3/23) (R univ), scale (20/23) (R A),
    scale (20/(23*(n:ℝ))) (fun x => Z x / 4 - H x)] at lo
  have hc := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 20/(23*(n:ℝ)) by positivity) cross
  change _ ≤ (n:ℝ) * V
  linarith only [lo,upper univ,upper A,hc]

end
end MmsReoffer

theorem mms_half_winners_thirty_one_sixtieths (n m : ℕ) (hn : 0 < n)
    (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i) ∧
      ∀ S T, v i (S ∪ T) ≤ v i S + v i T) :
    ∃ σ : Fin m → Fin n, 60 * (Finset.univ.filter fun i =>
      (1/2:ℝ) * maximin_share (v i) n ≤ v i (bundle_of σ i)).card ≥ 31*n := open Finset MmsReoffer in by
  classical
  let W (i : Fin n) (S : Finset (Fin m)) := (1/2:ℝ)*maximin_share (v i) n ≤ v i S
  have mono : ∀ i S T, S ⊆ T → W i S → W i T :=
    fun i S T h w => le_trans w ((hv i).2.1.2 S T h)
  obtain ⟨C,hC⟩ := mms_share_blocks hn v (fun i => (hv i).2.2)
  let win (σ : Fin m → Fin n) := (univ.filter fun i => W i (bundle_of σ i)).card
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨σ,_,best⟩ := exists_max_image univ win univ_nonempty
  have cap : AtMost W (win σ) := by
    intro B S ok sep
    let τ (e : Fin m) := if h : ∃ i ∈ B, e ∈ S i then h.choose else (⟨0,hn⟩ : Fin n)
    suffices B.card ≤ win τ by exact_mod_cast this.trans (best τ (mem_univ _))
    refine card_le_card (fun i hi => mem_filter.mpr ⟨mem_univ _,mono i _ _ ?_ (ok i hi)⟩)
    intro e he
    have ex : ∃ j ∈ B, e ∈ S j := ⟨i,hi,he⟩
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [τ,dif_pos ex]
    exact Classical.byContradiction fun ne =>
      disjoint_left.mp (sep _ ex.choose_spec.1 _ hi ne) ex.choose_spec.2 he
  refine ⟨σ,?_⟩
  change 31*n ≤ 60*win σ
  suffices (31:ℝ)*n ≤ 60*win σ by exact_mod_cast this
  by_contra! bad
  have hn' : 0 < (n:ℝ) := by positivity
  let l := 1 / (1000*((n:ℝ)*m+1))
  have hl : 0 < l := by unfold l; positivity
  have eq : l * (1000*((n:ℝ)*m+1)) = 1 := one_div_mul_cancel (by positivity)
  have dn : 0 < l/(n:ℝ) := by positivity
  obtain ⟨L,large⟩ := exists_nat_gt (1 / (l / (n:ℝ)))
  have capL : 1 ≤ l / n * L := by rw [mul_comm]; exact ((div_lt_iff₀ dn).mp large).le
  choose p p0 p1 hp using fun i => late_strategy hl hn capL (mono i) (hC i).1 (hC i).2
  have lb := late_global W cap hn mono hl p p0 p1 hp
  rw [Fintype.card_fin] at lb
  have small : 3 * (win σ:ℝ)/(23*n) < 7/100 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [bad,hn']
  rw [mul_sub, mul_div_cancel₀ _ hn'.ne'] at lb
  linarith only [lb,small,bad,eq,hl]
