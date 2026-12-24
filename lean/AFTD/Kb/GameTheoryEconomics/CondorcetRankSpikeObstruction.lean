import AFTD.Prelude

/-!
# condorcet_rank_spike_obstruction

Topic: social_choice   Node: 4efe3f7e65c2

Provenance: original. Related work: OP-4157, IN-2670. Independent rank-gate analysis for condorcet_dimension_le_four. See state/campaigns/condorcet_four_tools/spike.md. Background on opposition at https://hexagonmath.org/pdf/2611.00898v1 and https://arxiv.org/abs/2506.22133.

For every four sorted indices i≤j≤k≤l<9 the natural number RankSpike.joint i j k l times 10000 to the fourth power is at least RankSpike.D times the product of RankSpike.price at those indices. For i from zero through eight, RankSpike.joint i 8 8 8 is respectively 111/1000, 21/100, 3/10, 64/100, 61/100, 69/100, 75/100, 9/10, and 1 times RankSpike.D, expressed by clearing denominators. The values of RankSpike.H at 4 through 7 are respectively at least .111,.21,.3,.64. Every table J of type ℕ → ℕ → ℝ satisfying RankSpike.Reply J has RankSpike.wins J strictly less than .497.
-/

open Finset
namespace RankSpike

def flag (i a : ℕ) : ℕ :=
  if i < 4 then if a ≤ i then 3366 else 0
  else if a + 4 ≤ i then 3366
  else match a with
    | 1 => 646
    | 2 => 1122
    | 3 => 1881
    | _ => 2431

def price : ℕ → ℕ
  | 0 => 1110
  | 1 => 2100
  | 2 => 3000
  | 3 => 6400
  | 4 => 5773
  | 5 => 6770
  | 6 => 7401
  | 7 => 8945
  | _ => 10000

def pair (i j a b : ℕ) := flag i a * flag j b + flag i b * flag j a

def block (i j k l : ℕ) : ℕ :=
  pair i j 0 0 * pair k l 0 0 +
  136 * pair i j 0 0 * pair k l 0 1 +
  32 * pair i j 0 1 * pair k l 4 4 +
  228 * pair i j 1 4 * pair k l 4 4 +
  163 * pair i j 2 3 * pair k l 3 3 +
  197 * pair i j 2 3 * pair k l 3 4 +
  234 * pair i j 3 3 * pair k l 4 4 +
  9 * pair i j 3 4 * pair k l 4 4

def joint (i j k l : ℕ) : ℕ :=
  block i j k l + block i k j l + block i l j k +
  block j k i l + block j l i k + block k l i j

def D : ℕ := 24000 * 3366 ^ 4

def test (i j k l : ℕ) : Bool :=
  decide (D * price i * price j * price k * price l ≤ joint i j k l * 10000^4)

def allTests : Bool :=
  (List.range 9).all fun l => (List.range (l+1)).all fun k =>
    (List.range (k+1)).all fun j => (List.range (j+1)).all fun i => test i j k l

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
lemma passed : allTests = true := by decide +kernel

lemma checks (i j k l : ℕ) (a : i ≤ j) (b : j ≤ k) (c : k ≤ l) (d : l < 9) :
    D * price i * price j * price k * price l ≤ joint i j k l * 10000 ^ 4 := by
  have h := passed
  simp only [allTests,List.all_eq_true,List.mem_range,test,decide_eq_true_eq] at h
  exact h _ d _ (Nat.lt_succ_of_le c) _ (Nat.lt_succ_of_le b) _ (Nat.lt_succ_of_le a)

noncomputable def H (r : ℕ) : ℝ := (joint r r r r : ℝ) / D

def Reply (J : ℕ → ℕ → ℝ) : Prop :=
  (∀ i<4, ∀ j<4, 0 ≤ J i j) ∧
  (∑ j ∈ range 4, J 0 j) = H 4 ∧
  (∑ j ∈ range 4, J 1 j) = H 5-H 4 ∧
  (∑ j ∈ range 4, J 2 j) = H 6-H 5 ∧
  (∑ j ∈ range 4, J 3 j) = 1-H 6 ∧
  (∑ i ∈ range 4, J i 0) = 0.61 ∧
  (∑ i ∈ range 4, J i 1) = 0.08 ∧
  (∑ i ∈ range 4, J i 2) = 0.06 ∧
  (∑ i ∈ range 4, J i 3) = 0.25 ∧
  H 5 * J 0 2 = H 4 * (J 0 2+J 1 2)

noncomputable def wins (J : ℕ → ℕ → ℝ) :=
  ∑ i ∈ range 4, ∑ j ∈ range 4, if i ≤ j then J i j else 0

lemma identities :
    joint 0 8 8 8 * 1000 = 111 * D ∧ joint 1 8 8 8 * 100 = 21 * D ∧
    joint 2 8 8 8 * 10 = 3 * D ∧ joint 3 8 8 8 * 100 = 64 * D ∧
    joint 4 8 8 8 * 100 = 61 * D ∧ joint 5 8 8 8 * 100 = 69 * D ∧
    joint 6 8 8 8 * 100 = 75 * D ∧ joint 7 8 8 8 * 10 = 9 * D ∧
    joint 8 8 8 8 = D := by decide +kernel

lemma cdf :
    0.111 ≤ H 4 ∧ H 4 ≤ 0.1111 ∧ 0.30388 ≤ H 5 ∧ H 5 ≤ 0.3039 ∧
    0.3524 ≤ H 6 ∧ H 6 ≤ 0.35247 ∧ 0.67 ≤ H 7 := by
  have a : (0:ℝ) < D := by norm_num [D]
  unfold H
  norm_num only [le_div_iff₀ a,div_le_iff₀ a]
  norm_num [joint,block,pair,flag,D]

lemma bound (J : ℕ → ℕ → ℝ) (h : Reply J) : wins J < 0.497 := by
  obtain ⟨nn,r0,_,r2,_,_,c1,c2,c3,eq⟩ := h
  obtain ⟨a,b,c,d,_,f,_⟩ := cdf
  have p (i j : ℕ) (hi : i<4) (hj : j<4) := nn i hi j hj
  unfold wins
  norm_num [sum_range_succ] at r0 r2 c1 c2 c3 ⊢
  have z : 0.111 * (J 0 2+J 1 2) ≤ 0.3039 * J 0 2 := by
    exact (mul_le_mul_of_nonneg_right a (add_nonneg (p 0 2 (by decide) (by decide)) (p 1 2 (by decide) (by decide)))).trans
      (eq.ge.trans (mul_le_mul_of_nonneg_right d (p 0 2 (by decide) (by decide))))
  linarith only [r0,r2,c1,c2,c3,z,b,c,f,p 0 1 (by decide) (by decide),p 0 3 (by decide) (by decide),p 2 0 (by decide) (by decide),p 2 1 (by decide) (by decide),p 2 3 (by decide) (by decide),p 3 1 (by decide) (by decide),p 3 2 (by decide) (by decide)]

end RankSpike

theorem condorcet_rank_spike_obstruction :
    (∀ i j k l : ℕ, i ≤ j → j ≤ k → k ≤ l → l < 9 →
      RankSpike.D * RankSpike.price i * RankSpike.price j * RankSpike.price k *
        RankSpike.price l ≤ RankSpike.joint i j k l * 10000^4) ∧
    (RankSpike.joint 0 8 8 8 * 1000 = 111 * RankSpike.D ∧
     RankSpike.joint 1 8 8 8 * 100 = 21 * RankSpike.D ∧
     RankSpike.joint 2 8 8 8 * 10 = 3 * RankSpike.D ∧
     RankSpike.joint 3 8 8 8 * 100 = 64 * RankSpike.D ∧
     RankSpike.joint 4 8 8 8 * 100 = 61 * RankSpike.D ∧
     RankSpike.joint 5 8 8 8 * 100 = 69 * RankSpike.D ∧
     RankSpike.joint 6 8 8 8 * 100 = 75 * RankSpike.D ∧
     RankSpike.joint 7 8 8 8 * 10 = 9 * RankSpike.D ∧
     RankSpike.joint 8 8 8 8 = RankSpike.D) ∧
    (0.111 ≤ RankSpike.H 4 ∧ 0.21 ≤ RankSpike.H 5 ∧ 0.3 ≤ RankSpike.H 6 ∧ 0.64 ≤ RankSpike.H 7) ∧
    (∀ J : ℕ → ℕ → ℝ, RankSpike.Reply J → RankSpike.wins J < 0.497) := by
  refine ⟨RankSpike.checks, RankSpike.identities, ?_, RankSpike.bound⟩
  obtain ⟨a,_,b,_,c,_,d⟩ := RankSpike.cdf
  exact ⟨a,by linarith,by linarith,by linarith⟩
