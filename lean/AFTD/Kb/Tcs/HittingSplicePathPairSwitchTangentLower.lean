import AFTD.Prelude
import AFTD.Kb.Tcs.HittingSplicePathPairGain
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchBound
import AFTD.Kb.Tcs.HittingSpliceMixedCubicLimit
import AFTD.Kb.Tcs.HittingSplicePathPairSwitchPoint

/-!
# hitting_splice_path_pair_switch_tangent_lower

Topic: graphs   Node: 9c1156703a44

Provenance: helper lemma. Finite path-pair and mixed-potential estimates for the rooted hitting-time splice question OP-3055, following the index in arXiv:2611.34295 and AFTD’s rooted splice decomposition.

For every nonnegative m,t,a with 2a≤t, the path-pair gain minus its signed baseline is at least m(m−1)a(a+1)−am(m²−1)/3.
-/

open Finset SpliceLine
namespace SpliceTangent

def err (m t a i j : ℕ) : ℚ :=
  |coord m t 0 j-coord m t 0 i|-|coord m t a j-coord m t a i|-2*(m:ℚ)*signedStep t a i j

def credit (m a s i : ℕ) : ℚ := 2*((m:ℚ)-s)*(2*((a:ℚ)-i)-s)

theorem point (m t a i j s : ℕ) (ha : 2*a ≤ t) (hij : i < j) (hi : i < a)
    (hs : 0 < s) (hsm : s < m) (heq : i+j+s=t) : credit m a s i ≤ err m t a i j := by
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
  have htarget : 2*((a:ℚ)-i)-s ≤ (j:ℚ)-i := by
    linarith only [heq',show 2*(a:ℚ) ≤ t by exact_mod_cast ha]
  have hcap : 2*((a:ℚ)-i)-s ≤ 2*((min j a : ℕ)-(i:ℕ):ℚ) := by
    rcases le_total j a with h|h
    · rw [min_eq_left h]; linarith only [htarget,show (i:ℚ) ≤ j by exact_mod_cast hij.le]
    · rw [min_eq_right h]; linarith only [Nat.cast_nonneg (α:=ℚ) s]
  have hmin : 0 ≤ ((min j a : ℕ)-(i:ℕ):ℚ) := sub_nonneg.mpr (by exact_mod_cast le_min hij.le hi.le)
  have hdiff := mul_le_mul_of_nonneg_left hcap hm'
  have hmore := mul_nonneg (Nat.cast_nonneg (α:=ℚ) s) hmin
  have hu' := mul_le_mul_of_nonneg_left htarget hm'
  have hh : ¬ t ≤ i+j := by omega
  unfold credit err
  change _ ≤ |u|-|v|-2*(m:ℚ)*signedStep t a i j
  simp only [signedStep,if_neg hh,neg_one_mul,min_eq_left hi.le,mul_neg,← hd,abs_of_nonneg hpos]
  rcases le_total v 0 with hv|hv
  · rw [abs_of_nonpos hv]; nlinarith only [hu,hu']
  · rw [abs_of_nonneg hv]; nlinarith only [hd,hdiff,hmore]

theorem total_err (m t a : ℕ) (ha : 2*a ≤ t) :
    hitting_splice_path_pair_gain m t a - baseline m t a = pairs t (err m t a) := by
  unfold baseline
  rw [← signed_total t a ha]
  simp only [hitting_splice_path_pair_gain,pairs,mul_sum,← sum_sub_distrib,err]

end SpliceTangent

open Finset SpliceLine SpliceTangent
namespace SpliceTangent

def mark (m t a s i j : ℕ) : ℚ :=
  if 0 < s ∧ i+j+s=t ∧ i<a then credit m a s i else 0

theorem mark_point (m t a i j : ℕ) (ha : 2*a ≤ t) (hij : i<j) :
    (∑ s ∈ range m, mark m t a s i j) ≤ err m t a i j := by
  by_cases hh : ∃ s < m, 0 < s ∧ i+j+s=t ∧ i<a
  · obtain ⟨s,hsm,hs,he,hi⟩ := hh
    rw [sum_eq_single s]
    · rw [mark,if_pos ⟨hs,he,hi⟩]; exact point _ _ _ _ _ _ ha hij hi hs hsm he
    · intro k hk hne; unfold mark; rw [if_neg (by omega)]
    · intro h; exact (h (mem_range.mpr hsm)).elim
  · have hzero : (∑ s ∈ range m, mark m t a s i j)=0 := by
      apply sum_eq_zero
      intro s hs
      exact if_neg (fun he => hh ⟨s,mem_range.mp hs,he⟩)
    rw [hzero]; exact (hitting_splice_path_pair_switch_point m t a i j ha hij.le).1

theorem diag (m t a s : ℕ) (ha : 2*a ≤ t) (hsm : s < m) (hs : 0<s) :
    2*((m:ℚ)-s)*((a:ℚ)*(a+1)-a*s) ≤ pairs t (mark m t a s) := by
  rw [pairs_rect]
  have hr (i : ℕ) : (if i<a then credit m a s i else 0) ≤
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
      · have hs' : 2*a ≤ 2*i+s := by omega
        apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sub_nonneg.mpr (by exact_mod_cast hsm.le)))
        linarith only [show 2*(a:ℚ) ≤ 2*i+s by exact_mod_cast hs']
      · rfl
  refine le_trans ?_ (sum_le_sum (fun i hi => hr i))
  rw [truncate_sum _ _ (by omega : a ≤ t+1)]
  simp only [credit,← mul_sum,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_id]
  exact le_of_eq (by ring)

theorem comm_pairs (t n : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    (∑ s ∈ range n, pairs t (f s)) = pairs t (fun i j => ∑ s ∈ range n, f s i j) := by
  unfold pairs
  rw [sum_comm]
  apply sum_congr rfl; intro j hj; rw [sum_comm]

theorem moment (m a : ℕ) :
    (∑ s ∈ range m, if s=0 then 0 else 2*((m:ℚ)-s)*((a:ℚ)*(a+1)-a*s)) =
    (m:ℚ)*(m-1)*a*(a+1) - a*m*(m^2-1)/3 := by
  cases m with
  | zero => simp
  | succ k =>
    rw [sum_range_succ']
    simp only [Nat.cast_succ,Nat.succ_ne_zero,if_false,if_true,add_zero]
    have he (i : ℕ) : 2*((k:ℚ)+1-(i+1))*((a:ℚ)*(a+1)-a*(i+1)) =
        2*k*a^2 - (2*a*k+2*a^2)*(i:ℚ) + 2*a*(i:ℚ)^2 := by ring
    simp_rw [he]
    rw [sum_add_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const,card_range,nsmul_eq_mul,
      sum_id,← mul_sum,SpliceMixed.second_moment]
    ring
end SpliceTangent

open SpliceTangent

theorem hitting_splice_path_pair_switch_tangent_lower (m t a : ℕ) (ha : 2*a ≤ t) :
    (m:ℚ)*(m-1)*a*(a+1) - a*m*(m^2-1)/3 ≤
      hitting_splice_path_pair_gain m t a - baseline m t a := by
  rw [total_err m t a ha,← moment]
  calc
    _ ≤ ∑ s ∈ range m, pairs t (mark m t a s) := by
      apply sum_le_sum; intro s hs
      by_cases h : s=0
      · subst s; simp [pairs,mark]
      · rw [if_neg h]; exact diag m t a s ha (mem_range.mp hs) (by omega)
    _ = _ := comm_pairs t m (mark m t a)
    _ ≤ _ := by
      apply sum_le_sum; intro j hj
      apply sum_le_sum; intro i hi
      exact mark_point _ _ _ _ _ ha (mem_range.mp hi)
