import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankReplicationMesh
import AFTD.Kb.GameTheoryEconomics.CondorcetRankDescendingPrices

/-!
# condorcet_rank_replication_envelope

Topic: social_choice   Node: fbf53e115636

Provenance: helper lemma. OP-4157, IN-2610. Testing uniform rank rules for condorcet_four_opposition_of_rank_calibration in the four-seat election problem of https://hexagonmath.org/pdf/2611.00898v1. See state/campaigns/condorcet_four_tools/diagonal_dual.md.

On 2000m bins let a profile, a diagonal and a mass function satisfy explicit conditional bounds on the upper bins and a global bound on missed copies. A tail allocation H between zero and one has mass at most the uniform mass on every prefix starting at the threshold j. For u the threshold divided by 2000m, the quantity 1 minus u plus u squared times the square of one minus the tail-weighted sum of fourth-power increments is at least .501.
-/

open Finset
set_option maxHeartbeats 3600000
set_option maxRecDepth 4000
namespace RankDual

lemma rest_step (q : ℕ → ℕ) (i : ℕ) (hi : i<2000) :
    rest q i = rest q (i+1)+q i := by
  unfold rest
  rw [show 2000-i=2000-(i+1)+1 by omega,acc,show 1999-(2000-(i+1))=i by omega]

lemma blocks (q : ℕ → ℕ) (m j : ℕ) (h : ℝ) (hm : 0 < m)
    (mh : (m:ℝ)*h=1/2000) (jle : j ≤ 2000) :
    ∑ i ∈ Ico (j*m) (2000*m), scale (q (i/m))*h = integral q j := by
  induction jle using Nat.decreasingInduction with
  | self => simp [integral,rest,acc]
  | of_succ j hj ih =>
    have h0 : j*m ≤ (j+1)*m := Nat.mul_le_mul_right _ (Nat.le_succ _)
    have h1 : (j+1)*m ≤ 2000*m := Nat.mul_le_mul_right _ hj
    rw [← sum_Ico_consecutive _ h0 h1,ih]
    have b : (∑ i ∈ Ico (j*m) ((j+1)*m), scale (q (i/m))*h) =
        (Ico (j*m) ((j+1)*m)).card • (scale (q j)*h) := by
      rw [← sum_const]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨l,r⟩ := mem_Ico.mp hi
      have d : i/m=j := le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hm).mpr r))
        ((Nat.le_div_iff_mul_le hm).mpr l)
      rw [d]
    rw [b,Nat.card_Ico,show (j+1)*m-j*m=m by rw [Nat.succ_mul];omega,nsmul_eq_mul]
    unfold integral scale
    rw [rest_step q j hj]
    push_cast
    linarith only [congrArg (fun x : ℝ => x*q j) mh]

lemma suffix (q : ℕ → ℕ) (m j k : ℕ) (h : ℝ) (hm : 0 < m) (hh : 0 < h)
    (mh : (m:ℝ)*h=1/2000) (kl : k ≤ 2000) (low : k*m ≤ j) :
    ∑ i ∈ Ico j (2000*m), scale (q (i/m))*h ≤ integral q k := by
  rw [← blocks q m k h hm mh kl]
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico low le_rfl)
    fun i _ _ => mul_nonneg (scale_nn _) hh.le

lemma descend (m j : ℕ) (hm : 0 < m) (lo : 980*m ≤ j) (hi : j+1<2000*m) :
    price ((j+1)/m) ≤ price (j/m) := by
  have kj := Nat.div_mul_le_self j m
  have up := (Nat.div_lt_iff_lt_mul hm).mpr (show j<2000*m by omega)
  have l := (Nat.le_div_iff_mul_le hm).mpr lo
  have h1 : j+1 ≤ (j/m+1)*m :=
    (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self _)
  have h2 : j/m ≤ (j+1)/m := Nat.div_le_div_right (Nat.le_succ j)
  have h3 := Nat.div_le_div_right (c:=m) h1
  rw [Nat.mul_div_cancel _ hm] at h3
  rcases (show (j+1)/m = j/m ∨ (j+1)/m = j/m+1 by omega) with r|r
  · rw [r]
  rw [r]
  exact (mesh _ l up).down

lemma use_bound (m j : ℕ) (h ρ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (mh : (m:ℝ)*h=1/2000) (lo : 980*m ≤ j) (hi : j<2000*m)
    (hp : 0 ≤ ρ)
    (D d loss H : ℕ → ℝ)
    (test : ∀ i ∈ Ico j (2000*m),
      D i ≤ price (i/m)*d i + h*(11/10*loss i + ρ*RankDual.rate (i/m)))
    (fd : ∀ i ∈ range (2000*m), 0 ≤ loss i)
    (cost : (∑ i ∈ range (2000*m), h*loss i) ≤ 266/10000-301/1000*ρ)
    (prob : ∀ i ∈ Ico j (2000*m), 0 ≤ H i ∧ H i ≤ 1)
    (budget : ∀ k, j ≤ k → k ≤ 2000*m →
      (∑ i ∈ Ico j k, d i * H i) ≤ ((k:ℝ)-j)*h) :
    97074/100000-integral rr (j/m) ≤
      1-(∑ i ∈ Ico j (2000*m), D i*H i) := by
  let S := Ico j (2000*m)
  have p (i) (hi : i ∈ S) := mem_Ico.mp hi
  have item (i : ℕ) (hi : i ∈ S) :
      D i*H i ≤ price (i/m)*(d i*H i)+ (11/10*(h*loss i)+ρ*(RankDual.rate (i/m)*h)) := by
    have x := fd i (mem_range.mpr (p i hi).2)
    have y : 0 ≤ RankDual.rate (i/m) := scale_nn _
    have u := mul_le_mul_of_nonneg_right (test i hi) (prob i hi).1
    have v := mul_le_of_le_one_right
      (show 0 ≤ h*(11/10*loss i+ρ*RankDual.rate (i/m)) by positivity) (prob i hi).2
    linarith only [u,v]
  have all := sum_le_sum item
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at all
  have fee : ∑ i ∈ S, h*loss i ≤ 266/10000-301/1000*ρ := by
    refine le_trans ?_ cost
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.mpr (p i hi).2) (fun i hi _ => mul_nonneg hh.le (fd i hi))
  have z : ∑ i ∈ S, RankDual.rate (i/m)*h ≤ 3311/10000 := by
    refine le_trans (suffix zz m j 980 h hm hh mh (by decide) lo) ?_
    have k := Nat.cast_le (α:=ℝ) |>.mpr redraw_cost
    unfold integral
    push_cast at k
    linarith only [k]
  have z1 := condorcet_rank_descending_prices j (2000*m) hi.le h
    (fun i => price (i/m)) (fun i => d i*H i) (fun i _ => scale_nn _)
    (fun i ij it => descend m i hm (lo.trans ij) it) budget
  have z2 := suffix rr m j (j/m) h hm hh mh ((Nat.div_lt_iff_lt_mul hm).mpr hi).le
    (Nat.div_mul_le_self j m)
  have g : ∑ i ∈ S, price (i/m)*(d i*H i) ≤ integral rr (j/m) := z1.trans z2
  change _ ≤ 1-(∑ i ∈ S, D i*H i)
  rw [← mul_sum] at fee
  linarith only [g,all,fee,mul_le_mul_of_nonneg_left z hp]

end RankDual

open RankDual

theorem condorcet_rank_replication_envelope (m j : ℕ) (h ρ : ℝ)
    (hm : 0 < m) (hh : 0 < h) (mh : (m:ℝ)*h=1/2000)
    (hj : j ≤ 2000*m) (hp : 0 ≤ ρ) (hp' : ρ ≤ 82/1000)
    (A B d c loss H : ℕ → ℝ)
    (fd : ∀ i ∈ Finset.range (2000*m), 0 ≤ loss i)
    (cost : (∑ i ∈ Finset.range (2000*m), h*loss i) ≤ 266/10000-301/1000*ρ)
    (prob : ∀ i ∈ Finset.Ico j (2000*m), 0 ≤ H i ∧ H i ≤ 1)
    (budget : ∀ k, j ≤ k → k ≤ 2000*m →
      (∑ i ∈ Finset.Ico j k, d i * H i) ≤ ((k:ℝ)-j)*h)
    (profile : ∀ i ∈ Finset.Ico j (2000*m), 980*m ≤ i →
      let t : ℝ := i*h
      0 ≤ A i ∧ A i ≤ A (i+1) ∧ 0 ≤ B i ∧ B i ≤ A (i+1) ∧
      A (i+1)^2 ≤ ((i:ℝ)+1)*h ∧
      (1-ρ)*((3*t-1)/(2*t))+ρ*t ≤ A (i+1) ∧
      t^2*(A (i+1)-A i) ≤ h*((1-ρ)/2+ρ*t^2) ∧
      min h ((t+h)^4-t^4) - c i ≤ h*loss i ∧
      ((t+h)^4-t^4)*(A (i+1)-B i) ≥ (1-ρ)*(t+h)^2*c i ∧
      t^2*(A (i+1)^4-A i^4) + ((t+h)^2-t^2)*(A (i+1)^4-B i^4) ≤ d i) :
    501/1000 ≤ 1-(j:ℝ)*h + ((j:ℝ)*h)^2*
      (1-(∑ i ∈ Finset.Ico j (2000*m), (A (i+1)^4-A i^4)*H i))^2 := by
  have full : ((2000*m:ℕ):ℝ)*h=1 := by push_cast; linarith only [mh]
  rcases hj.eq_or_lt with rfl|lt
  · rw [full]
    norm_num
  by_cases lo : 980*m ≤ j
  · let D := fun i => A (i+1)^4-A i^4
    have test (i) (hi : i ∈ Ico j (2000*m)) :
        D i ≤ price (i/m)*d i + h*(11/10*loss i+ρ*RankDual.rate (i/m)) := by
      obtain ⟨l,r⟩ := mem_Ico.mp hi
      obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := profile i hi (lo.trans l)
      exact condorcet_rank_replication_mesh m i h ρ _ _ _ _ _ _ hm hh mh (lo.trans l) r hp hp'
        (fd i (mem_range.mpr r)) p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
    have b := use_bound m j h ρ hm hh mh lo lt hp D d loss H test fd cost prob budget
    have g := mesh (j/m) ((Nat.le_div_iff_mul_le hm).mpr lo)
      ((Nat.div_lt_iff_lt_mul hm).mpr lt)
    obtain ⟨p,q⟩ := position m j h hm hh mh
    have nn : 0 ≤ RankDual.t (j/m) := by unfold RankDual.t; positivity
    refine g.target.trans (add_le_add (by linarith only [q,hh]) ?_)
    exact mul_le_mul (pow_le_pow_left₀ nn p 2) (pow_le_pow_left₀ g.enough b 2)
      (sq_nonneg _) (sq_nonneg _)
  have bound : (j:ℝ)*h ≤ 49/100 := by
    have a : (j:ℝ) ≤ 980*m := by exact_mod_cast (le_of_not_ge lo)
    linarith only [mul_le_mul_of_nonneg_right a hh.le,mh]
  refine le_trans (show (501:ℝ)/1000 ≤ 1-j*h by linarith) ?_
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
