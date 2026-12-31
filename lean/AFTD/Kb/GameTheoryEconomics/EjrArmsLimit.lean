import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrArmsCounts
import AFTD.Kb.GameTheoryEconomics.EjrArmsCore
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidStrip
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.EjrArmsPeak
import AFTD.Kb.GameTheoryEconomics.EjrArmsFrame
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_arms_limit

Topic: social_choice   Node: 1e660cd33449

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. The absolute balance cap puts the list length below 2t+3. At least 2t−2 marked purchases would then leave Z without a witness. Apply the fee bound to both cores and sum with the remaining upper endpoints, obtaining a contradiction to the budget.

Take t≥11, n=3t², a=3, and a four-demand system. There are two disjoint fresh cores X,Y of size t² each. H,K extend X,Y respectively by five fresh voters each with four shared, and by t−5 private seeds each. The other demands extend X and Y by the same t further seeds Z. In every prepaid scheme the number of purchases drawn from {H,K} is strictly below 2(t−1), counting repetitions.
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

variable {S D C Z : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {c r : Fin n → ℕ} {L : ℕ}

lemma totalBound (p : Frame n t) (eq : n=3*(t*t))
    (s : scheme p.S p.D p.dem P 3 t L M c r) :
    L*(M.length*t*t+p.D.card+p.S.card) ≤ ∑ i ∈ p.S, r i := by
  have u := s.2.2.2.2.2.2.1
  linarith only [u,congrArg (fun j => L*M.length*j) eq]

lemma lengthBound (p : Frame n t) (eq : n=3*(t*t)) (ht : 11≤t)
    (s : scheme p.S p.D p.dem P 3 t L M c r) :
    M.length < 2*t+3 := by
  have upper : M.length*t*t+p.D.card+p.S.card ≤ p.S.card*(1+t) := by
    apply Nat.le_of_mul_le_mul_left _ s.1
    linarith only [totalBound p eq s,max_sum s (Subset.refl p.S)]
  by_contra! many
  linarith only [upper,congrArg (· * t) p.sc,Nat.mul_le_mul_right (t*t) many,
    Nat.zero_le p.D.card,ht]

lemma sumFrame (p : Frame n t) (s : scheme p.S p.D p.dem P 3 t L M c r)
    {l : ℕ} (z : ∀ i ∈ p.z, initial p.D M i=2+l) :
    (∑ i ∈ p.S, r i) + (2*t*t+t)*(L*(1+t)) ≤
      (∑ i ∈ p.x, r i) + (∑ i ∈ p.y, r i) + t*(L*(3+l)) + p.S.card*(L*(1+t)) := by
  have zs : p.z ⊆ p.S := p.zd.trans p.ds
  have payZ : ∑ i ∈ p.z, r i ≤ t*(L*(3+l)) := by
    have sum : t*(L*(3+l)) = ∑ _i ∈ p.z, L*(3+l) := by rw [sum_const,smul_eq_mul,p.zc]
    rw [sum]
    apply sum_le_sum
    intro i m
    have h := (s.2.2.2.2.2.1 i (zs m)).2.1
    rw [z i m,show 1+(2+l)=3+l by omega] at h
    exact h
  let A := p.x ∪ p.y ∪ p.z
  have sub : A ⊆ p.S := union_subset (union_subset (p.xh.trans p.hs) (p.yk.trans p.ks)) zs
  have dj : Disjoint (p.x ∪ p.y) p.z := by
    refine disjoint_left.mpr fun i m w => ?_
    rcases mem_union.mp m with u|u
    · exact disjoint_left.mp p.xd u (p.zd w)
    exact disjoint_left.mp p.yd u (p.zd w)
  have size := card_sdiff_add_card_eq_card sub
  have cash := max_sum s (show p.S \ A ⊆ p.S from sdiff_subset)
  have cut := EJRStrip.partition_sum (f:=r) sub
  have card : A.card=2*t*t+t := by
    unfold A
    rw [card_union_of_disjoint dj,card_union_of_disjoint p.xy,p.xc,p.yc,p.zc]
    ring
  have e : ∑ i ∈ A, r i = (∑ i ∈ p.x, r i) + (∑ i ∈ p.y, r i) + ∑ i ∈ p.z,r i := by
    unfold A
    rw [sum_union dj,sum_union p.xy]
  rw [card] at size
  linarith only [cut,cash,congrArg (· * (L*(1+t))) size,payZ,e]

end EJRArms
open EJRArms Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000

theorem ejr_arms_limit {n t L : ℕ} (ht : 11≤t) (eq : n=3*(t*t)) (p : Frame n t)
    {P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (s : scheme p.S p.D p.dem P 3 t L M c r) :
    marked {p.H,p.K} M < 2*(t-1) := by
  obtain ⟨v,w,l,len,num,x,y,z⟩ := ejr_arms_counts ht p s.2.2.2.1
  by_contra! many
  have low (i : Fin n) (m : i ∈ p.z) : initial p.D M i ≤ t := by
    rw [z i m]
    have b := lengthBound p eq ht s
    omega
  have A := ejr_arms_core eq s (C:=p.x) (Z:=p.z) (by simp [Frame.dem])
    (p.xh.trans p.hs) (p.zd.trans p.ds) p.xc p.zc x low
  have B := ejr_arms_core eq s (C:=p.y) (Z:=p.z) (by simp [Frame.dem])
    (p.yk.trans p.ks) (p.zd.trans p.ds) p.yc p.zc y low
  have large : l+2*t ≤ M.length+2 := by omega
  have lt : L*10 < L*t := Nat.mul_lt_mul_of_pos_left ht s.1
  linarith only [A,B,totalBound p eq s,sumFrame p s z,Nat.mul_le_mul_left (L*t) large,
    congrArg (fun j => L*j) p.dc,congrArg (fun j => L*t*j) p.sc,lt,
    congrArg (fun j => L*t*t*j) len,congrArg (fun j => L*t*j) len]
