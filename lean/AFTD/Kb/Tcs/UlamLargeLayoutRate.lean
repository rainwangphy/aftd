import AFTD.Prelude
import AFTD.Kb.Tcs.UlamUniformOutsiderLoss
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamUniformRadiusOne
import AFTD.Kb.Tcs.UlamLiftedLayoutLoss
import AFTD.Kb.Tcs.UlamLayoutRateLower
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamRarePositionCharge
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ulam_large_layout_rate

Topic: combinatorics   Node: 502bb365de17

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/layout-3959.md

There exists an absolute T such that for every t≥T the least natural C satisfying ULayoutRate t C is t. The rate condition says that for every n=d+t and family F of permutations pairwise sharing a subsequence of length at least t, some set S of t labels and some G contained in F satisfy (C+1)|F|≤C n!/t!+|G|, and distinct members of G differ in the position of a label outside S.
-/

set_option maxHeartbeats 1300000
open Finset UBound

theorem ulam_large_layout_rate :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → IsLeast {C : ℕ | ULayoutRate t C} t := by
  classical
  obtain ⟨L,rad⟩ := ulam_uniform_radius_one
  obtain ⟨K,cross⟩ := ulam_uniform_outsider_loss
  obtain ⟨T,high⟩ := USolid.threshold (max L K) 6
  refine ⟨T+128,fun t ht => ?_⟩
  obtain ⟨large,four,rp⟩ := high t (by omega)
  refine ⟨?_,fun C h => ulam_layout_rate_lower t C four h⟩
  intro n d dn F anti
  let M := n.descFactorial d
  have wide : 128 ≤ t := by omega
  by_cases small : (t+1)*F.card ≤ t*M
  · obtain ⟨S,_,st⟩ := exists_subset_card_eq (show t ≤ (univ : Pool n).card by
      rw [card_univ,Fintype.card_fin]; omega)
    exact ⟨S,∅,st,empty_subset _,by simp,by simpa [M] using small⟩
  have need : 5*M ≤ 6*F.card := by
    by_contra! no
    have h : 5*(t+1) ≤ 6*t := by omega
    apply small
    have step := Nat.mul_le_mul_right M h
    have up := Nat.mul_le_mul_left (t+1) no.le
    linarith only [step,up]
  obtain ⟨V,b,h,sz,le,G,gf,inside,tiny⟩ := rad n t d dn ((le_max_left _ _).trans large) F anti need
  let r := Nat.clog 2 (t+2)
  have grow : (t+1)*((t+1)*(t+2)) ≤ 2^(r^12) := by
    have p : t+2 ≤ 2^r := Nat.le_pow_clog (by decide) _
    have e : 3*r ≤ r^12 := by
      have rr : 6 ≤ r := rp
      have hi : r^2 ≤ r^12 := Nat.pow_le_pow_right (by omega) (by decide)
      exact le_trans (by rw [pow_two]; exact Nat.mul_le_mul_right r (by omega)) hi
    calc
      _ ≤ 2^r*(2^r*2^r) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) p)
      _ = 2^(3*r) := by rw [← pow_add, ← pow_add,show r+(r+r)=3*r by omega]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) e
  let R : Pool n := univ \ V
  have undo : univ \ R = V := by ext; simp [R]
  have vn : V.card ≤ n := by simpa using card_le_univ V
  have rd : R.card + 2*h = d := by
    unfold R
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  have eps : ((t+1)*((t+1)*(t+2)))*(F.card-G.card) ≤ M :=
    (Nat.mul_le_mul_right _ grow).trans tiny
  rcases (show h = 0 ∨ h = 1 by omega) with h0|h1
  · subst h
    have vt : V.card = t := by omega
    let P := F ∩ cylinder b R
    have pure (a) (ha : a ∈ P) : Same a b V := by
      have e := mem_cylinder.mp (mem_inter.mp ha).2
      rwa [undo] at e
    have gp : G ⊆ P := by
      intro a ha
      exact mem_inter.mpr ⟨gf ha, mem_cylinder.mpr (by
        rw [undo]; exact UBound.same_zero (Nat.eq_zero_of_le_zero (inside a ha)))⟩
    have pf : P ⊆ F := inter_subset_left
    refine ⟨V,P,vt,pf,?_,?_⟩
    · intro a ha c hc keep
      exact fill a c R (by rw [undo]; exact (pure a ha).trans (pure c hc).symm)
        (fun i hi => keep i (mem_sdiff.mp hi).2)
    let O := F \ P
    have outside (a) (ha : a ∈ O) : ¬ Same a b V := by
      intro he
      obtain ⟨af,no⟩ := mem_sdiff.mp ha
      exact no (mem_inter.mpr ⟨af,mem_cylinder.mpr (by rw [undo]; exact he)⟩)
    have pair (a) (ha : a ∈ O) (c) (hc : c ∈ P) : t ≤ ulam_lcs n a c := by
      have u := anti a (mem_sdiff.mp ha).1 c (pf hc)
      rwa [show n-d=t by omega] at u
    have loss := cross n t d dn ((le_max_right _ _).trans large) V vt b O P outside pure pair
    have oo : O.card = F.card-P.card := card_sdiff_of_subset pf
    have highP : 2*F.card ≤ M+P.card := by
      have pay : 64*O.card ≤ 2^(r^2)*O.card := by
        have six : 6 ≤ r := rp
        have hh := Nat.le_self_pow (by decide : 2 ≠ 0) r
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ r^2))
      have highG : 128*(F.card-G.card) ≤ M := by
        have u : 128 ≤ (t+1)*((t+1)*(t+2)) :=
          (show 128 ≤ 128*(1*1) by decide).trans
            (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))
        exact (Nat.mul_le_mul_right _ u).trans eps
      have pl : t*M ≤ (t+1)*F.card := (lt_of_not_ge small).le
      have good : 127*M ≤ 128*F.card := by
        by_contra! no
        have cost := Nat.mul_le_mul_right M (show (t+1)*127 ≤ 128*t by omega)
        linarith only [cost,Nat.mul_lt_mul_of_pos_left no (show 0<t+1 by omega),pl]
      have gc := card_le_card gp
      have pp : P.card ≤ M := by
        have u : P ⊆ cylinder b R := inter_subset_right
        exact (card_le_card u).trans_eq (by rw [card_cylinder,show R.card=d by omega])
      have mp : 0 < M := Nat.descFactorial_pos.mpr (by omega)
      change min M (2^(r^2)*O.card) ≤ 32*(M-P.card) at loss
      omega
    have gt := card_le_card pf
    have ub : F.card ≤ M := by omega
    have gain := Nat.mul_le_mul_left (t-1) ub
    rw [Nat.sub_mul,one_mul,Nat.sub_mul,one_mul] at gain
    have am := Nat.le_mul_of_pos_left M (show 0<t by omega)
    have af := Nat.le_mul_of_pos_left F.card (show 0<t by omega)
    change (t+1)*F.card ≤ t*M+P.card
    rw [add_mul,one_mul]
    omega
  · subst h
    have rd2 : R.card+2 = d := by omega
    have price : M = (t+1)*(t+2)*n.descFactorial R.card := by
      unfold M
      rw [show d=R.card+1+1 by omega,Nat.descFactorial_succ,Nat.descFactorial_succ,
        show n-(R.card+1) = t+1 by omega,show n-R.card=t+2 by omega,← mul_assoc]
    have tiny' : (t+1)*(F.card-G.card) ≤ n.descFactorial R.card := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < (t+1)*(t+2) by positivity)
      rw [← price,← mul_assoc,mul_comm ((t+1)*(t+2)) (t+1)]
      exact eps
    exact ulam_lifted_layout_loss dn (by omega) F G R b rd2 gf (by rw [undo]; exact inside) tiny'
