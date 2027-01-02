import AFTD.Prelude
import AFTD.Kb.Tcs.UlamRankProjectionLoss
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamRankProjection
import AFTD.Kb.Tcs.UlamRankCriterion
import AFTD.Kb.Tcs.UlamComplementaryGapCollision
import AFTD.Kb.Tcs.UlamGapTotal
import AFTD.Kb.Tcs.UlamGapCap
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_rank_projection_three

Topic: combinatorics   Node: 3df26f3c8d18

Provenance: helper lemma. OP-4544, IN-4064. Conjecture 1 of arXiv:2403.02276 for common length three and Section 6 of arXiv:2612.40620. Auxiliary step toward ulam_three_anticode. See state/campaigns/ulam_three_anticode/projection-loss.md. The auxiliary statement is not asserted by those papers.

For any n let Q be a set of m≥3 of the n labels, x,y distinct in Q and F a permutation family satisfying Anti F (n−3) with at least n descending n−3 members. Suppose the sum of the two URankProjection bills at Q,x,y is at most 4(m+1) times m descending m−3 for every A,B⊆F whose cross pairs have dist(a,b,Q)+3≤m. Then there is S⊆Q of size three such that F is precisely the cylinder fixing the relative order on S of some word. Also S contains distinct u,v such that for every A,B⊆F the two bills at S,u,v sum to at most sixteen, without a cross condition.
-/

open Finset UBound URankProjection UProjectLoss
namespace UProjectLoss
variable {n : ℕ}

lemma restores {Q : Pool n} (F : Fam n) (free : savings Q F = 0) (a : Word n) (af : a ∈ F) :
    cylinder a (univ \ Q) ⊆ F := by
  have incl : Q.card ≤ n := by simpa using card_le_univ Q
  have h : credit Q (chunk Q F (code Q a)) ≤ savings Q F :=
    single_le_sum (f:=fun k => credit Q (chunk Q F k)) (fun _ _ => Nat.zero_le _)
      (mem_image_of_mem (code Q) af)
  let H := chunk Q F (code Q a)
  have c : n.descFactorial (n-Q.card) ≤ H.card := by
    by_cases eq : Q.card = n
    · have ne : H.Nonempty := ⟨a,mem_filter.mpr ⟨af,rfl⟩⟩
      simpa [eq] using card_pos.mpr ne
    have two : 2 ≤ 2^(n-Q.card) := by
      simpa using Nat.pow_le_pow_right (n:=2) (by decide) (show 1 ≤ n-Q.card by omega)
    unfold credit at h
    unfold H
    omega
  have sub : H ⊆ cylinder a (univ \ Q) := by
    intro b hb
    exact mem_cylinder.mpr (by simpa using (belongs (a:=a) (Q:=Q) (F:=F) b hb))
  have eq : H = cylinder a (univ \ Q) := eq_of_subset_of_card_le sub (by
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]; exact c)
  rw [← eq]
  exact filter_subset _ _

lemma tiny {S : Pool n} (s3 : S.card = 3) (a : Word n) (F : Fam n)
    (hf : F = cylinder a (univ \ S)) :
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ A ⊆ F, URankProjection.bill S x y A ≤ 8 := by
  have r := UGapMatch.full_rank a S
  rw [s3] at r
  obtain ⟨x,hx,rx⟩ := mem_image.mp (show 0 ∈ S.image (rk a S) by rw [r]; decide)
  obtain ⟨y,hy,ry⟩ := mem_image.mp (show 2 ∈ S.image (rk a S) by rw [r]; decide)
  refine ⟨x,hx,y,hy,fun e => by subst y; omega,?_⟩
  intro A hA
  have sub : A.image (code S) ⊆ {code S a} := by
    intro k hk
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    have wf := hA hw
    rw [hf,mem_cylinder] at wf
    have same : Same w a S := by simpa using wf
    rw [mem_singleton]
    funext i
    by_cases hi : i ∈ S
    · simp only [code,if_pos hi,rk]
      exact congrArg card (filter_congr (fun t ht => same t ht i hi))
    simp [code,hi]
  refine (sum_le_sum_of_subset sub (f:=fun k => URankProjection.charge S.card (k x) (k y))).trans ?_
  rw [sum_singleton,s3]
  simp only [code,if_pos hx,if_pos hy,rx,ry]
  decide

end UProjectLoss

set_option maxHeartbeats 1000000

theorem ulam_rank_projection_three {n : ℕ} (Q : Pool n) (hq : 3 ≤ Q.card)
    (x y : Fin n) (hx : x ∈ Q) (hy : y ∈ Q) (xy : x ≠ y)
    (F : Fam n) (ha : Anti F (n-3)) (big : n.descFactorial (n-3) ≤ F.card)
    (test : ∀ A ⊆ F, ∀ B ⊆ F, (∀ a ∈ A, ∀ b ∈ B, UBound.dist a b Q + 3 ≤ Q.card) →
      URankProjection.bill Q x y A + URankProjection.bill Q x y B ≤ 4*(Q.card+1)*Q.card.descFactorial (Q.card-3)) :
    ∃ S ⊆ Q, S.card = 3 ∧ (∃ a, F = cylinder a (univ \ S)) ∧
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∀ A ⊆ F, ∀ B ⊆ F,
        URankProjection.bill S u v A + URankProjection.bill S u v B ≤ 16 := by
  have size : Q.card ≤ n := by simpa using card_le_univ Q
  have hn : 3 ≤ n := by omega
  have h := ulam_rank_projection_loss Q hq x y hx hy F ha test
  have cost : (∑ w ∈ F, pos w y) ≤ (∑ w ∈ F, pos w x) + ∑ w ∈ F, (pos w y - pos w x) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun w _ => by omega
  have cap := (ulam_gap_cap (x:=x) (y:=y) hn F ha).1
  rw [ulam_gap_total hn xy] at cap
  have free : savings Q F = 0 := by
    have z : (n+1)*savings Q F ≤ 0 := by
      nlinarith only [h,cost,cap,Nat.mul_le_mul_left (n+1) big]
    exact Nat.eq_zero_of_le_zero (Nat.le_of_mul_le_mul_left (by simpa using z : (n+1)*savings Q F ≤ (n+1)*0)
      (Nat.succ_pos n))
  obtain ⟨L,a,lc,eq⟩ := ulam_rank_criterion hn F ha big
    ⟨x,y,xy,ulam_rank_projection Q hq x y hx hy F ha test⟩
  let S := (univ : Pool n) \ L
  have s3 : S.card = 3 := by
    rw [show S = univ \ L by rfl,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,lc]
    omega
  have full : F = cylinder a (univ \ S) := by simpa [S] using eq
  have inside := restores F free a (by rw [eq,mem_cylinder]; exact Same.refl _ _)
  obtain ⟨W,ws,w3,_⟩ := ulam_complete_order_meet (by decide : 2 ≤ 3) hn F ha S Q a a full.ge inside
  have we : W = S := eq_of_subset_of_card_le (ws.trans inter_subset_left) (by omega)
  obtain ⟨u,hu,v,hv,uv,p⟩ := tiny s3 a F full
  refine ⟨S,by rw [← we]; exact ws.trans inter_subset_right,s3,⟨a,full⟩,u,hu,v,hv,uv,?_⟩
  intro A ha B hb
  exact Nat.add_le_add (p A ha) (p B hb)
