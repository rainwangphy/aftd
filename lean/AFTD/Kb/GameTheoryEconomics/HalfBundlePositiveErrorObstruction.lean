import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.Lottery

/-!
# half_bundle_positive_error_obstruction

Topic: fair_division   Node: eb2067788f57

Provenance: original. Related work: OP-4146, IN-3199, two-menu price reduction. The common quantile and positive error obstruction in state/campaigns/subadditive_half_bundle_conditional_lottery_six_sevenths/wider.md. Use cyclic pairs of omissions for the second menu in place of all pairs, retaining the same unit prices and loads.

For each real matching column capacity q with 1/60 < q ≤ 23/50 there are k = 2h+1 ≤ 11 goods with h ≥ 1, positive loads b,d with b+d+q = 1, and one unit-price matching row with weights x between zero and q summing to X = min(1,kq). There are request lotteries p on the two truth values and r on optional indices in Fin k. The true request is the entire row with probability b, and each present index j requests T(j) of size k−2, with total load d on each good. False and absent labels are empty. Each nonempty label has price one, all others zero. Each two-set cover of the row has a side of size at least h+1, and every two-set cover of each T(j) has a side of size at least h. Disjoint grants meeting the two size thresholds exhaust the row. The sum X plus both expected prices is at most two. Yet for every positive ρ with (b+d)/ρ ≤ 7/6, every real V with r-probability of a price strictly above V at most d/ρ, and every nonnegative function P on the truth values satisfying first price plus V ≤ 1+P at both labels, X plus the p-expectation of P strictly exceeds 7/6.
-/

open Finset
set_option maxHeartbeats 1500000

namespace HalfQuantile

lemma choose_size (q : ℝ) (lo : 1/60 < q) (hi : q ≤ 23/50) :
    ∃ k h : ℕ, 1 ≤ h ∧ k = 2*h+1 ∧ k ≤ 11 ∧
      (k:ℝ)-2 < k*(6*(1-q)/7) ∧ 7/6 < 1-q + min 1 (k*q) := by
  rcases lt_or_ge (1/12) q with h|h
  · refine ⟨3,1,by decide,by decide,by decide,?_,?_⟩
    · norm_num; linarith
    rw [← sub_lt_iff_lt_add',lt_min_iff]
    norm_num <;> constructor <;> linarith
  rcases lt_or_ge (1/24) q with h'|h'
  · refine ⟨5,2,by decide,by decide,by decide,?_,?_⟩
    · norm_num; linarith
    rw [← sub_lt_iff_lt_add',lt_min_iff]
    norm_num <;> constructor <;> linarith
  rcases lt_or_ge (1/36) q with h''|h''
  · refine ⟨7,3,by decide,by decide,by decide,?_,?_⟩
    · norm_num; linarith
    rw [← sub_lt_iff_lt_add',lt_min_iff]
    norm_num <;> constructor <;> linarith
  rcases lt_or_ge (1/48) q with h₃|h₃
  · refine ⟨9,4,by decide,by decide,by decide,?_,?_⟩
    · norm_num; linarith
    rw [← sub_lt_iff_lt_add',lt_min_iff]
    norm_num <;> constructor <;> linarith
  refine ⟨11,5,by decide,by decide,by decide,?_,?_⟩
  · norm_num; linarith
  rw [← sub_lt_iff_lt_add',lt_min_iff]
  norm_num <;> constructor <;> linarith

-- Cyclically omit two consecutive goods in each request.
lemma cycle (k : ℕ) (hk : 3 ≤ k) :
    ∃ T : Fin k → Finset (Fin k), (∀ j, (T j).card = k-2) ∧
      ∀ e, (univ.filter fun j => e ∈ T j).card = k-2 := by
  letI : NeZero k := ⟨by omega⟩
  let a : Fin k := ⟨1,by omega⟩
  have ha : a ≠ 0 := fun h => Nat.one_ne_zero (congrArg Fin.val h)
  have step (i : Fin k) : i+a ≠ i :=
    fun h => ha (add_left_cancel (h.trans (add_zero i).symm))
  let T := fun i : Fin k => (univ.erase i).erase (i+a)
  refine ⟨T,fun j => ?_,fun e => ?_⟩
  · unfold T
    rw [card_erase_of_mem (mem_erase.mpr ⟨step j,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] <;> omega
  have ne : e-a ≠ e := fun h => step e (sub_eq_iff_eq_add.mp h).symm
  have eq : (univ.filter fun j => e ∈ T j) = (univ.erase e).erase (e-a) := by
    ext i
    simp only [T,mem_filter,mem_univ,true_and,mem_erase,and_true,
      ne_eq,eq_sub_iff_add_eq]
    exact and_congr (not_congr eq_comm) (not_congr eq_comm)
  rw [eq,card_erase_of_mem (mem_erase.mpr ⟨ne,mem_univ _⟩),
    card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] <;> omega

end HalfQuantile

theorem half_bundle_positive_error_obstruction (q : ℝ) (lo : 1/60 < q) (hi : q ≤ 23/50) :
    ∃ (k h : ℕ) (b d : ℝ) (x : Fin k → ℝ) (T : Fin k → Finset (Fin k))
      (p : Bool → ℝ) (r : Option (Fin k) → ℝ),
      1 ≤ h ∧ k = 2*h+1 ∧ k ≤ 11 ∧ 0 < b ∧ 0 < d ∧ b+d+q = 1 ∧
      (∀ e, 0 ≤ x e ∧ x e ≤ q) ∧ (∑ e, x e) = min 1 (k*q) ∧
      p ∈ Lottery ℝ Bool ∧ r ∈ Lottery ℝ (Option (Fin k)) ∧ p true = b ∧
      (∀ e, (∑ j, if e ∈ T j then r (some j) else 0) = d) ∧
      (∀ j, (T j).card = k-2) ∧
      (∀ A B : Finset (Fin k), univ ⊆ A ∪ B → h+1 ≤ A.card ∨ h+1 ≤ B.card) ∧
      (∀ j (A B : Finset (Fin k)), T j ⊆ A ∪ B → h ≤ A.card ∨ h ≤ B.card) ∧
      (∀ A B : Finset (Fin k), Disjoint A B → h+1 ≤ A.card → h ≤ B.card →
        A ∪ B = univ) ∧
      (∑ e, x e) + p true + (∑ j, r (some j)) ≤ 2 ∧
      ∀ (ρ V : ℝ) (P : Bool → ℝ), 0 < ρ → (b+d)/ρ ≤ 7/6 →
        (∑ j : Option (Fin k), if V < (if Option.isSome j then (1:ℝ) else 0) then r j else 0) ≤ d/ρ →
        (∀ i, 0 ≤ P i) → (∀ i : Bool, (if i then (1:ℝ) else 0) + V ≤ 1 + P i) →
        7/6 < (∑ e, x e) + ∑ i, p i * P i := by
  obtain ⟨k,h,hh,hk,h11,gap,room⟩ := HalfQuantile.choose_size q lo hi
  have k3 : 3 ≤ k := by omega
  obtain ⟨T,size,deg⟩ := HalfQuantile.cycle k k3
  have k3r : (3:ℝ) ≤ k := by exact_mod_cast k3
  have kp : 0 < (k:ℝ) := by linarith
  have qp : 0 < q := by linarith
  let X := min 1 ((k:ℝ)*q)
  have xl : 0 ≤ X := le_min zero_le_one (mul_nonneg kp.le qp.le)
  have xh : X ≤ 1 := min_le_left _ _
  let x : Fin k → ℝ := fun _ => X / k
  have xsum : (∑ e, x e) = X := by
    change (∑ _e : Fin k, X / k) = X
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact mul_div_cancel₀ X kp.ne'
  have xbd (e) : 0 ≤ x e ∧ x e ≤ q := by
    refine ⟨div_nonneg xl kp.le,(div_le_iff₀ kp).mpr ?_⟩
    rw [mul_comm]; exact min_le_right _ _
  change 7/6 < 1-q + X at room
  let w := min ((1-q+X-7/6)/k) (q/2)
  have wp : 0 < w := lt_min (div_pos (by linarith) kp) (by linarith)
  have wq : w ≤ q/2 := min_le_right _ _
  have wk : w*k ≤ 1-q+X-7/6 := (le_div_iff₀ kp).mp (min_le_left _ _)
  let d := ((k:ℝ)-2)*w
  let b := 1-q-d
  have dp : 0 < d := mul_pos (by linarith) wp
  have extra : 7/6 < X + b := by unfold b d; linarith only [wk,wp]
  have bp : 0 < b := by linarith
  have total : b+d+q = 1 := by unfold b; ring
  have sm : (k:ℝ)*w ≤ 1 := by linarith
  let p : Bool → ℝ := fun i => if i then b else 1-b
  let r : Option (Fin k) → ℝ := fun j => if j.isSome then w else 1-k*w
  have ps : p ∈ Lottery ℝ Bool := by
    constructor
    · intro i; cases i <;> simp [p] <;> linarith
    simp [Fintype.sum_bool,p]
  have rs : r ∈ Lottery ℝ (Option (Fin k)) := by
    constructor
    · intro j; cases j <;> simp [r] <;> linarith
    simp [Fintype.sum_option,r,nsmul_eq_mul]
  refine ⟨k,h,b,d,x,T,p,r,hh,hk,h11,bp,dp,total,xbd,xsum,ps,rs,rfl,?_,size,?_,?_,?_,?_,?_⟩
  · intro e
    change (∑ j, if e ∈ T j then w else 0) = d
    rw [← sum_filter,sum_const,deg,nsmul_eq_mul,Nat.cast_sub (by omega : 2 ≤ k)]
    norm_num [d]
  · intro A B cov
    have t := (card_le_card cov).trans (card_union_le A B)
    rw [card_univ,Fintype.card_fin] at t
    omega
  · intro j A B cov
    have t := (card_le_card cov).trans (card_union_le A B)
    rw [size] at t
    omega
  · intro A B dis ha hb
    apply eq_univ_of_card
    have upper := card_le_univ (A ∪ B)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at upper ⊢
    omega
  · rw [xsum]
    change X + b + (∑ _j : Fin k, w) ≤ 2
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold b d
    linarith only [wq,xh]
  intro ρ V P pos rat tail nn high
  have rh : 6*(1-q)/7 ≤ ρ := by linarith only [total,(div_le_iff₀ pos).mp rat]
  have mass : d/ρ < (k:ℝ)*w := by
    apply (div_lt_iff₀ pos).mpr
    have gt := gap.trans_le (mul_le_mul_of_nonneg_left rh kp.le)
    unfold d
    linarith only [mul_lt_mul_of_pos_right gt wp]
  have V1 : 1 ≤ V := by
    by_contra! lt
    rw [Fintype.sum_option] at tail
    have aux : 0 ≤ if V < (0:ℝ) then r none else 0 := by split; exact rs.1 none; exact le_rfl
    change (if V < 0 then r none else 0) +
      (∑ _j : Fin k, if V < 1 then w else 0) ≤ d/ρ at tail
    rw [if_pos lt,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at tail
    linarith only [aux,mass,tail]
  have big : 1 ≤ P true := by
    have t := high true
    change 1 + V ≤ 1 + P true at t
    linarith
  rw [xsum,Fintype.sum_bool]
  have bound : b ≤ p true * P true := by
    change b ≤ b * P true
    simpa using mul_le_mul_of_nonneg_left big bp.le
  linarith only [extra,bound,mul_nonneg (ps.1 false) (nn false)]
