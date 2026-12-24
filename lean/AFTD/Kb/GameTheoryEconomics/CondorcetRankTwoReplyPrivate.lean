import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetRankTwoReplyIff

/-!
# condorcet_rank_two_reply_private

Topic: social_choice   Node: 55a8c7b975ae

Provenance: helper lemma. OP-4157, IN-2670. Private-rank approach to condorcet_dimension_le_four. The opposition question is motivated by https://hexagonmath.org/pdf/2611.00898v1 and the upper bound https://arxiv.org/abs/2506.22133. See state/campaigns/condorcet_four_tools/conditional_logs.md.

On n=2d positive equally weighted ballots with ranks M,T below n, suppose the fourth, third and seventh common-cutoff floors of RankSlots.Powers hold. For each a<b≤n with b/n≥.63, assume that on the ballots with T≥a there are four functions valued in [.4,1] whose total deficit from one summed over all four is at most 4(n−b), with sum of their pointwise products at most the count with M<b and T≥a. There are uniform replies Y,Z such that Y≥M on at least d ballots and Z≥max(Y,T) on at least d ballots.
-/

open Finset RankSlots

namespace RankPrivacy
set_option maxHeartbeats 1200000

lemma extend (x : ℝ) (h : 2/5 ≤ x ∧ x ≤ 1) (f : ℝ → ℝ)
    (line : (3:ℝ)/5*f x = (1-x)*f (2/5)+(x-2/5)*f 1)
    (l : 0 ≤ f (2/5)) (r : 0 ≤ f 1) : 0 ≤ f x := by
  linarith only [line,mul_nonneg (sub_nonneg.mpr h.2) l,mul_nonneg (sub_nonneg.mpr h.1) r]

lemma corners {x y z w : ℝ} (a : 2/5 ≤ x ∧ x ≤ 1) (b : 2/5 ≤ y ∧ y ≤ 1)
    (c : 2/5 ≤ z ∧ z ≤ 1) (d : 2/5 ≤ w ∧ w ≤ 1) :
    (23:ℝ)/50 ≤ x*y*z*w+(4-x-y-z-w)/4 := by
  rw [← sub_nonneg]
  apply extend x a (fun i => i*y*z*w+(4-i-y-z-w)/4-23/50) (by ring)
  · apply extend y b (fun i => (2/5)*i*z*w+(4-(2/5)-i-z-w)/4-23/50) (by ring)
    · apply extend z c (fun i => (2/5)*(2/5)*i*w+(4-(2/5)-(2/5)-i-w)/4-23/50) (by ring)
      · apply extend w d (fun i => (2/5)*(2/5)*(2/5)*i+(4-(2/5)-(2/5)-(2/5)-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
      · apply extend w d (fun i => (2/5)*(2/5)*1*i+(4-(2/5)-(2/5)-1-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
    · apply extend z c (fun i => (2/5)*1*i*w+(4-(2/5)-1-i-w)/4-23/50) (by ring)
      · apply extend w d (fun i => (2/5)*1*(2/5)*i+(4-(2/5)-1-(2/5)-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
      · apply extend w d (fun i => (2/5)*1*1*i+(4-(2/5)-1-1-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
  · apply extend y b (fun i => 1*i*z*w+(4-1-i-z-w)/4-23/50) (by ring)
    · apply extend z c (fun i => 1*(2/5)*i*w+(4-1-(2/5)-i-w)/4-23/50) (by ring)
      · apply extend w d (fun i => 1*(2/5)*(2/5)*i+(4-1-(2/5)-(2/5)-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
      · apply extend w d (fun i => 1*(2/5)*1*i+(4-1-(2/5)-1-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
    · apply extend z c (fun i => 1*1*i*w+(4-1-1-i-w)/4-23/50) (by ring)
      · apply extend w d (fun i => 1*1*(2/5)*i+(4-1-1-(2/5)-i)/4-23/50) (by ring)
        · norm_num
        · norm_num
      · apply extend w d (fun i => 1*1*1*i+(4-1-1-1-i)/4-23/50) (by ring)
        · norm_num
        · norm_num

lemma plateau {x : ℝ} (h : 0 ≤ x) :
    x ≤ 37/100+x^3+x^7 ∧ x ≤ 23/50+27/50*x^3+x^7 := by
  constructor
  · have a := RankSlots.tangent h 3 (53/100) (by norm_num)
    have b := RankSlots.tangent h 3 (531/1000) (by norm_num)
    have c := RankSlots.tangent h 7 (53/100) (by norm_num)
    have d := RankSlots.tangent h 7 (531/1000) (by norm_num)
    norm_num at a b c d
    linarith only [a,b,c,d]
  have a := RankSlots.tangent h 3 (616/1000) (by norm_num)
  have b := RankSlots.tangent h 3 (617/1000) (by norm_num)
  have c := RankSlots.tangent h 7 (616/1000) (by norm_num)
  have d := RankSlots.tangent h 7 (617/1000) (by norm_num)
  norm_num at a b c d
  linarith only [a,b,c,d]

variable {α : Type} [DecidableEq α] {U : Finset α} {n : ℕ} {M T : α → ℕ}

def Four (U : Finset α) (n : ℕ) (M T : α → ℕ) : Prop :=
  ∀ a b, a<b → b≤n → 63/100 ≤ (b:ℝ)/n →
    ∃ x y z w : α → ℝ,
      (∀ i ∈ U \ low U T a, (2/5 ≤ x i ∧ x i ≤ 1) ∧ (2/5 ≤ y i ∧ y i ≤ 1) ∧
        (2/5 ≤ z i ∧ z i ≤ 1) ∧ (2/5 ≤ w i ∧ w i ≤ 1)) ∧
      (∑ i ∈ U \ low U T a, (4-x i-y i-z i-w i)) ≤ 4*((n:ℝ)-b) ∧
      (∑ i ∈ U \ low U T a, x i*y i*z i*w i) ≤ ((low U M b \ low U T a).card:ℝ)

lemma unionId (F G : Finset α) :
    (F.card:ℝ)+(G \ F).card=G.card+((F \ G).card:ℝ) := by
  have e : F.card+(G \ F).card=G.card+(F \ G).card := by
    have a := card_sdiff_add_card_inter F G
    have b := card_sdiff_add_card_inter G F
    rw [inter_comm] at b
    omega
  exact_mod_cast e

lemma allCuts (hn : U.card=n) (np : 0<n) (p : Powers U n M T 7)
    (c : Four U n M T) : Cuts U n M T := by
  intro a b ab bn
  have pos : 0 < (n:ℝ) := by exact_mod_cast np
  let F := low U T a
  let G := low U M b
  let H := F ∩ low U M a
  have f : ((a:ℝ)/n)^3 ≤ (F.card:ℝ)/n := (p a (ab.le.trans bn)).2.1
  have h : ((a:ℝ)/n)^7 ≤ (H.card:ℝ)/n := (p a (ab.le.trans bn)).2.2
  have test : (a:ℝ)/n + (b:ℝ)/n ≤ 1+(F.card:ℝ)/n+(H.card:ℝ)/n+((G \ F).card:ℝ)/n := by
    obtain ⟨s,t⟩ := plateau (x:=(a:ℝ)/n) (by positivity)
    by_cases u : 63/100 ≤ (b:ℝ)/n
    · obtain ⟨x,y,z,w,hx,l,r⟩ := c a b ab bn u
      have sum : (∑ _i ∈ U \ F, (23:ℝ)/50) ≤ ∑ i ∈ U \ F,
          (x i*y i*z i*w i+(4-x i-y i-z i-w i)/4) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨a',b',c',d'⟩ := hx i hi
        exact corners a' b' c' d'
      rw [sum_const,nsmul_eq_mul,sum_add_distrib,← sum_div] at sum
      have card : ((U \ F).card:ℝ)+F.card=n := by
        exact_mod_cast (card_sdiff_add_card_eq_card (RankSlots.sub U T a)).trans hn
      have v : 23/50*((n:ℝ)-F.card) ≤ ((G \ F).card:ℝ)+n-b := by
        change (∑ i ∈ U \ F, (4-x i-y i-z i-w i)) ≤ _ at l
        change (∑ i ∈ U \ F, x i*y i*z i*w i) ≤ ((G \ F).card:ℝ) at r
        linarith only [l,r,sum,card]
      have d := div_le_div_of_nonneg_right v pos.le
      rw [mul_div_assoc,sub_div,sub_div,add_div,div_self pos.ne'] at d
      linarith only [f,h,t,d]
    linarith only [s,u,f,h,show (0:ℝ)≤((G \ F).card:ℝ)/n by positivity]
  have v := mul_le_mul_of_nonneg_left test pos.le
  simp only [mul_add,mul_one,mul_div_cancel₀ _ pos.ne'] at v
  have r : (a:ℝ)+b ≤ (n:ℝ)+G.card+H.card+(F \ G).card := by
    linarith only [v,unionId F G]
  change a+b≤n+G.card+H.card+(F \ G).card
  exact_mod_cast r

end RankPrivacy

theorem condorcet_rank_two_reply_private {α : Type} [DecidableEq α]
    (U : Finset α) (n d : ℕ) (hn : U.card=n) (np : 0<n) (half : n=2*d)
    (M T : α → ℕ) (mt : ∀ x ∈ U, M x < n) (tt : ∀ x ∈ U, T x < n)
    (p : RankSlots.Powers U n M T 7) (c : RankPrivacy.Four U n M T) :
    RankSlots.Two U n d M T := by
  exact (condorcet_rank_two_reply_iff U n d hn np half M T mt tt p).mpr
    (RankPrivacy.allCuts hn np p c)
