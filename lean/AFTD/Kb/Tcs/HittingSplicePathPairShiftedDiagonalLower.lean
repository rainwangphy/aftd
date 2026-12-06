import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchTangentLower
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchPoint

/-!
# hitting_splice_path_pair_shifted_diagonal_lower

Topic: graphs   Node: 5c5e211172fd

Provenance: helper lemma. AFTD fixed-order and fixed-girth unicyclic extremum question OP-3056, motivated by arXiv:2611.34295, Section 3. The criterion concerns the sum of the larger directed hit over all vertex pairs.

For unequal arms, the credit on diagonal s charges only the excess of s above b−a. The truncated sum over any initial set of switching diagonals is a lower bound for the within-path gain above its signed baseline.
-/

open Finset SpliceLine
namespace SpliceShiftCredit
def credit (m t a s i : ℕ) : ℚ := 2*((m:ℚ)-s)*(2*((a:ℚ)-i)-((s-(t-2*a):ℕ):ℚ))

theorem point (m t a i j s : ℕ) (ha : 2*a ≤ t) (hij : i < j) (hi : i < a)
    (hs : 0 < s) (hsm : s < m) (heq : i+j+s=t) : credit m t a s i ≤ SpliceTangent.err m t a i j := by
  let u := coord m t 0 j - coord m t 0 i
  let v := coord m t a j - coord m t a i
  have hd := rising m t a i j hij.le
  rw [min_eq_left hi.le] at hd
  change u-v = _ at hd
  have heq' : (i:ℚ)+j+s=t := by exact_mod_cast heq
  have hm' : 0 ≤ (m:ℚ)-s := sub_nonneg.mpr (by exact_mod_cast hsm.le)
  have hu : u=((m:ℚ)-s)*((j:ℚ)-i) := by
    dsimp [u]; rw [newDiff]; rw [← heq']; ring
  have hpos : 0 ≤ u := by rw [hu]; exact mul_nonneg hm' (sub_nonneg.mpr (by exact_mod_cast hij.le))
  have htr : 2*(a:ℚ)+s ≤ (t:ℚ)+((s-(t-2*a):ℕ):ℚ) := by exact_mod_cast (show 2*a+s ≤ t+(s-(t-2*a)) by omega)
  have htarget : 2*((a:ℚ)-i)-((s-(t-2*a):ℕ):ℚ) ≤ (j:ℚ)-i := by
    linarith only [heq',htr]
  have hcap : 2*((a:ℚ)-i)-((s-(t-2*a):ℕ):ℚ) ≤ 2*((min j a : ℕ)-(i:ℕ):ℚ) := by
    rcases le_total j a with h|h
    · rw [min_eq_left h]; linarith only [htarget,show (i:ℚ) ≤ j by exact_mod_cast hij.le]
    · rw [min_eq_right h]; linarith only [Nat.cast_nonneg (α:=ℚ) (s-(t-2*a))]
  have hmin : 0 ≤ ((min j a : ℕ)-(i:ℕ):ℚ) := sub_nonneg.mpr (by exact_mod_cast le_min hij.le hi.le)
  have hdiff := mul_le_mul_of_nonneg_left hcap hm'
  have hmore := mul_nonneg (Nat.cast_nonneg (α:=ℚ) s) hmin
  have hu' := mul_le_mul_of_nonneg_left htarget hm'
  have hh : ¬ t ≤ i+j := by omega
  unfold credit SpliceTangent.err
  change _ ≤ |u|-|v|-2*(m:ℚ)*signedStep t a i j
  simp only [signedStep,if_neg hh,neg_one_mul,min_eq_left hi.le,mul_neg,← hd,abs_of_nonneg hpos]
  rcases le_total v 0 with hv|hv
  · rw [abs_of_nonpos hv]; nlinarith only [hu,hu']
  · rw [abs_of_nonneg hv]; nlinarith only [hd,hdiff,hmore]

def mark (m t a s i j : ℕ) : ℚ :=
  if 0 < s ∧ i+j+s=t ∧ i<a then credit m t a s i else 0

theorem mark_point (m t a i j n : ℕ) (hn : n ≤ m) (ha : 2*a ≤ t) (hij : i<j) :
    (∑ s ∈ range n, mark m t a s i j) ≤ SpliceTangent.err m t a i j := by
  by_cases hh : ∃ s < n, 0 < s ∧ i+j+s=t ∧ i<a
  · obtain ⟨s,hsm,hs,he,hi⟩ := hh
    rw [sum_eq_single s]
    · rw [mark,if_pos ⟨hs,he,hi⟩]; exact point _ _ _ _ _ _ ha hij hi hs (hsm.trans_le hn) he
    · intro k hk hne; unfold mark; rw [if_neg (by omega)]
    · intro h; exact (h (mem_range.mpr hsm)).elim
  · have hzero : (∑ s ∈ range n, mark m t a s i j)=0 := by
      apply sum_eq_zero
      intro s hs
      exact if_neg (fun he => hh ⟨s,mem_range.mp hs,he⟩)
    rw [hzero]; exact (hitting_splice_path_pair_switch_point m t a i j ha hij.le).1

theorem diag (m t a s : ℕ) (ha : 2*a ≤ t) (hsm : s < m) (hs : 0<s) :
    2*((m:ℚ)-s)*((a:ℚ)*(a+1)-a*((s-(t-2*a):ℕ):ℚ)) ≤ pairs t (mark m t a s) := by
  rw [pairs_rect]
  have hr (i : ℕ) : (if i<a then credit m t a s i else 0) ≤
      ∑ j ∈ range (t+1), if i<j then mark m t a s i j else 0 := by
    by_cases h : i<a ∧ 2*i+s<t
    · obtain ⟨hi,h⟩ := h
      rw [if_pos hi,sum_eq_single (t-s-i)]
      · rw [if_pos (by omega),mark,if_pos ⟨hs,by omega,hi⟩]
      · intro j hj hn; simp only [mark]; split_ifs <;> (first | rfl | omega)
      · intro hn; exact (hn (mem_range.mpr (by omega))).elim
    · rw [sum_eq_zero (fun j hj => by
        simp only [mark]; split_ifs <;> (first | rfl | omega))]
      split_ifs with hi
      · have hs' : (2:ℚ)*a ≤ 2*i+((s-(t-2*a):ℕ):ℚ) := by exact_mod_cast (show 2*a ≤ 2*i+(s-(t-2*a)) by omega)
        apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hsm.le)))
        linarith only [hs']
      · rfl
  refine le_trans ?_ (sum_le_sum (fun i hi => hr i))
  rw [truncate_sum _ _ (by omega : a ≤ t+1)]
  simp only [credit,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_id]
  exact le_of_eq (by ring)

end SpliceShiftCredit

open SpliceShiftCredit in

theorem hitting_splice_path_pair_shifted_diagonal_lower (m a b n : ℕ)
    (hab : a ≤ b) (hn : n ≤ m) :
    (∑ s ∈ range n, if s=0 then (0:ℚ) else
        2*((m:ℚ)-s)*((a:ℚ)*(a+1)-a*((s-(b-a):ℕ):ℚ))) ≤
      hitting_splice_path_pair_gain m (a+b) a-SpliceLine.baseline m (a+b) a := by
  let t := a+b
  have ht : 2*a≤t := by dsimp [t]; omega
  rw [SpliceTangent.total_err m (a+b) a ht]
  change _ ≤ pairs t (SpliceTangent.err m t a)
  calc
    _ ≤ ∑ s ∈ range n, pairs t (mark m t a s) := by
      apply sum_le_sum
      intro s hs
      by_cases hz : s=0
      · subst s; simp [pairs,mark]
      · rw [if_neg hz,show b-a=t-2*a by dsimp [t]; omega]
        exact diag m t a s ht ((mem_range.mp hs).trans_le hn) (by omega)
    _ = pairs t (fun i j => ∑ s ∈ range n, mark m t a s i j) := SpliceTangent.comm_pairs t n (mark m t a)
    _ ≤ _ := by
      apply sum_le_sum; intro j hj
      apply sum_le_sum; intro i hi
      exact mark_point m t a i j n hn ht (mem_range.mp hi)
