import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCompleteSupportCore
import AFTD.Kb.Tcs.UlamUnfoldCylinder
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_two_extra_reduction

Topic: combinatorics   Node: deb1092b6bcc

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276, Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/folding-4048.md

Suppose 3 ≤ t ≤ n, F satisfies UBound.Anti F (n−t), has at least n.descFactorial (n−t) rows, and is different from every cylinder prescribing t letters. Suppose each member lies in a full cylinder in F prescribed on at most t+2 labels from W. Then there is such a noncylinder anticode G of at least the size of F, on the same ambient alphabet, with the same type of cover using only labels in one subset Q of W of size between t and t+6.
-/

set_option maxHeartbeats 1150000
open UBound Finset UFold
namespace UFold
variable {n t : ℕ}

lemma inside (F : Fam n) (big : n.descFactorial (n-t) ≤ F.card)
    (R : Pool n) (rt : R.card = t) (p : Word n) (h : ∀ a ∈ F, Same a p R) :
    F = cylinder p (univ \ R) := by
  have sub : F ⊆ cylinder p (univ \ R) :=
    fun a af => mem_cylinder.mpr (by simpa using h a af)
  exact eq_of_subset_of_card_le sub (by
    rw [card_cylinder,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,rt]
    exact big)

lemma support_bounds {W : Pool n} (ht : 2 ≤ t) (tn : t ≤ n) (F : Fam n)
    (big : n.descFactorial (n-t) ≤ F.card) (anti : Anti F (n-t))
    (generated : ∀ a ∈ F, ∃ S ⊆ W, cylinder a (univ \ S) ⊆ F) :
    t ≤ W.card ∧ ∀ a ∈ F, ∀ b ∈ F, ∃ U ⊆ W, t ≤ U.card ∧ Same a b U := by
  have common (a) (af : a ∈ F) (b) (bf : b ∈ F) :
      ∃ U ⊆ W, t ≤ U.card ∧ Same a b U := by
    obtain ⟨S,sw,one⟩ := generated a af
    obtain ⟨T,_,two⟩ := generated b bf
    obtain ⟨U,us,tu,eq⟩ := ulam_complete_order_meet ht tn F anti S T a b one two
    exact ⟨U,us.trans (inter_subset_left.trans sw),tu,eq⟩
  obtain ⟨a,af⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n t)).trans_le big)
  obtain ⟨_,us,tu,_⟩ := common _ af _ af
  exact ⟨tu.trans (card_le_card us),common⟩
end UFold

theorem ulam_two_extra_reduction {n t : ℕ} (ht : 3 ≤ t) (tn : t ≤ n)
    (W : Pool n) (F : Fam n) (ha : Anti F (n-t)) (big : n.descFactorial (n-t) ≤ F.card)
    (gen : ∀ a ∈ F, ∃ S ⊆ W, S.card ≤ t+2 ∧ cylinder a (univ \ S) ⊆ F)
    (bad : ¬ ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, F = cylinder p (univ \ T)) :
    ∃ (Q : Pool n) (G : Fam n), Q ⊆ W ∧ t ≤ Q.card ∧ Q.card ≤ t+6 ∧
      Anti G (n-t) ∧ F.card ≤ G.card ∧
      (∀ a ∈ G, ∃ S ⊆ Q, S.card ≤ t+2 ∧ cylinder a (univ \ S) ⊆ G) ∧
      (¬ ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, G = cylinder p (univ \ T)) := by
  classical
  induction h : W.card using Nat.strong_induction_on generalizing W F with
  | h m ih =>
    by_cases small : W.card ≤ t+6
    · have bound := support_bounds (W:=W) (by omega) tn F big ha (by
        intro a af
        obtain ⟨S,ss,_,g⟩ := gen a af
        exact ⟨S,ss,g⟩)
      exact ⟨W,F,Subset.rfl,bound.1,small,ha,le_rfl,gen,bad⟩
    choose! H hw size full using gen
    have meet : Meet F H t := fun a af b bf =>
      ulam_complete_order_meet (by omega) tn F ha _ _ a b (full a af) (full b bf)
    have ne := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n t)).trans_le big)
    have missing : ∃ X ⊆ W, X.card = 2 ∧ ∀ a ∈ F, ¬ X ⊆ H a := by
      by_contra! cover
      obtain ⟨R,rt,p,allR⟩ := ulam_complete_support_core (k:=2) (t:=t) W (by omega)
        F ne H size meet cover
      exact bad ⟨R,rt,p,inside F big R rt p fun a af => (allR a af).2⟩
    obtain ⟨X,xw,xc,miss⟩ := missing
    obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp xc
    have yw := xw (mem_insert_of_mem (mem_singleton_self y))
    have split (a) (af : a ∈ F) : x ∉ H a ∨ y ∉ H a := by
      by_contra! both
      exact miss a af (insert_subset both.1 (singleton_subset_iff.mpr both.2))
    have room (a) (af : a ∈ F) (b) (bf : b ∈ F) : (H a ∪ H b).card ≤ (t+2)+2 := by
      obtain ⟨U,us,tu,_⟩ := meet a af b bf
      have le := card_le_card us
      have eq := card_union_add_card_inter (H a) (H b)
      have sa := size a af
      have sb := size b bf
      omega
    obtain ⟨G,ga,gain,cov,gg⟩ := ulam_fold_pair (by omega) tn W x y (xw (by simp)) xy
      F ha H (fun a af => ⟨hw a af,size a af⟩) full split
      (fun a af b bf _ _ _ _ => room a af b bf)
    have gb := big.trans gain
    have notC : ¬ ∃ T : Pool n, T.card = t ∧ ∃ p : Word n, G = cylinder p (univ \ T) := by
      rintro ⟨T,rt,p,e⟩
      obtain ⟨a,ag⟩ := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n t)).trans_le gb)
      obtain ⟨S,sw,_,sf⟩ := gg a ag
      obtain ⟨U,us,tu,_⟩ := ulam_complete_order_meet (by omega) tn G ga T S p a e.ge sf
      have ut : U = T := eq_of_subset_of_card_le (us.trans inter_subset_left) (by omega)
      have ty : y ∉ T := by
        rw [← ut]
        exact fun hy => (mem_erase.mp (sw (mem_inter.mp (us hy)).2)).1 rfl
      have ord (b) (bg : b ∈ G) : Same b p T := by
        rw [e] at bg
        simpa using mem_cylinder.mp bg
      exact bad (ulam_unfold_cylinder ht F ha big x y T rt ty p
        fun b bf => (cov b bf).imp (ord _) (ord _))
    have lower : (W.erase y).card < m := by rw [card_erase_of_mem yw]; omega
    obtain ⟨Q,J,qs,qt,qc,ja,bj,gj,nj⟩ := ih _ lower (W.erase y) G ga gb gg notC rfl
    exact ⟨Q,J,qs.trans (erase_subset _ _),qt,qc,ja,gain.trans bj,gj,nj⟩
