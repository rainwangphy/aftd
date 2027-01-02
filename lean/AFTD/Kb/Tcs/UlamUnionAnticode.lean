import AFTD.Prelude
import AFTD.Kb.Tcs.UlamIntersectingOrderLayout
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamFullLayoutRigidity
import AFTD.Kb.Tcs.UlamLayoutProgram
import AFTD.Kb.Tcs.UlamTwoDenseOrders
import AFTD.Kb.Tcs.UlamNearlyCompleteOrder
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamSupportClique
import AFTD.Kb.Tcs.UlamGlueTriples
import AFTD.Kb.Tcs.UlamCrossExtensionDeficit
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLayoutRigidity

/-!
# ulam_union_anticode

Topic: combinatorics   Node: f6685dd5efd0

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/orders-3959.md

Let n,t be natural with 5 ≤ t ≤ n, and let F be a family of words on Fin n satisfying UBound.Anti F (n−t). Suppose for each a in F there is a pool S of t+1 labels such that UBound.cylinder a (Finset.univ ∖ S) ⊆ F. Then F.card ≤ n.descFactorial (n−t). Also, if F.card = n.descFactorial (n−t), there exist a pool S of size t and a word w on Fin n with F = UBound.cylinder w (Finset.univ ∖ S).
-/

open UBound Finset
set_option maxHeartbeats 1250000

theorem ulam_union_anticode {n t : ℕ} (ht : 5 ≤ t) (tn : t ≤ n)
    (F : Fam n) (ha : Anti F (n-t))
    (generated : ∀ a ∈ F, ∃ S : Pool n, S.card = t+1 ∧ cylinder a (univ \ S) ⊆ F) :
    F.card ≤ n.descFactorial (n-t) ∧ (F.card = n.descFactorial (n-t) →
      ∃ S : Pool n, S.card = t ∧ ∃ w : Word n, F = cylinder w (univ \ S)) := by
  classical
  by_cases low : F.card < n.descFactorial (n-t)
  · exact ⟨low.le,fun h => (low.ne h).elim⟩
  have big := le_of_not_gt low
  have ne := card_pos.mp ((Nat.descFactorial_pos.mpr (Nat.sub_le n t)).trans_le big)
  choose! f size full using generated
  have high (a) (af : a ∈ F) : n.descFactorial (n-(f a).card) <
      (F ∩ cylinder a (univ \ f a)).card + (t-1)^(n-(f a).card) := by
    rw [inter_eq_right.mpr (full _ af),card_cylinder,card_sdiff_of_subset (subset_univ _),
      card_univ,Fintype.card_fin]
    exact Nat.lt_add_of_pos_right (Nat.pow_pos (by omega))
  by_cases duplicate : ∃ a ∈ F, ∃ b ∈ F, f a = f b ∧ ¬ Same a b (f a)
  · obtain ⟨a,af,b,bf,eq,ab⟩ := duplicate
    have both := ulam_two_dense_orders ht (f a) (size a af) F ha a b af bf ab
      (high a af) (by rw [eq]; exact high b bf)
    refine ⟨both.1,fun he => ?_⟩
    obtain ⟨x,hx,w,h⟩ := both.2 he
    exact ⟨(f a).erase x,by rw [card_erase_of_mem hx,size _ af,Nat.add_sub_cancel],w,h⟩
  let A := F.image f
  have chooseRow (S) (hs : S ∈ A) : ∃ a ∈ F, f a = S := mem_image.mp hs
  choose! p pf key using chooseRow
  have st (S) (hs : S ∈ A) : S.card = t+1 := by
    rw [← key _ hs]
    exact size _ (pf _ hs)
  have both (S) (hs : S ∈ A) (T) (hu : T ∈ A) :
      t ≤ (S ∩ T).card ∧ Same (p S) (p T) (S ∩ T) := by
    by_cases same : S = T
    · subst T
      exact ⟨by rw [inter_self,st S hs]; omega,Same.refl _ _⟩
    have contains (V) (hv : V ∈ A) : cylinder (p V) (univ \ V) ⊆ F := by
      have h := full (p V) (pf V hv)
      rwa [key V hv] at h
    obtain ⟨U,sub,tu,agree⟩ := ulam_complete_order_meet (by omega) tn F ha S T (p S) (p T)
      (contains S hs) (contains T hu)
    have sc := st S hs
    have tc := st T hu
    have low : t ≤ (S ∩ T).card := tu.trans (card_le_card sub)
    have small : (S ∩ T).card ≤ t := by
      by_contra! large
      exact same ((eq_of_subset_of_card_le inter_subset_left
        (show S.card ≤ (S ∩ T).card by omega)).symm.trans
          (eq_of_subset_of_card_le inter_subset_right (by omega)))
    exact ⟨low,agree.mono (eq_of_subset_of_card_le sub (small.trans tu)).symm.subset⟩
  have cov (a) (af : a ∈ F) : ∃ S ∈ A, Same a (p S) S := by
    have fa : f a ∈ A := mem_image_of_mem f af
    refine ⟨f a,fa,?_⟩
    by_contra diff
    exact duplicate ⟨a,af,p (f a),pf _ fa,(key _ fa).symm,diff⟩
  obtain ⟨R,G,rt,gf,inj,rate⟩ := ulam_intersecting_order_layout (t:=t) (d:=n-t)
    (by omega) (by omega) F A p (ne.image f) st (fun _ h _ g => (both _ h _ g).1)
    (fun _ h _ g => (both _ h _ g).2) cov
  have sd : (univ \ R).card = n-t := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,rt]
  have hi := Nat.mul_le_mul_left (t+1) big
  rw [add_mul,one_mul] at hi
  have cover := (UAllMarks.cover R sd G inj).2 (by omega)
  obtain ⟨w,e⟩ := ulam_full_layout_rigidity R (by omega) F (by rwa [rt]) (by
    intro a
    obtain ⟨b,hb,h⟩ := cover a
    exact ⟨b,gf hb,h⟩)
  exact ⟨by rw [e,card_cylinder,sd],fun _ => ⟨R,rt,w,e⟩⟩
