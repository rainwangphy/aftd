import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThickExpansion
import AFTD.Kb.Tcs.UlamShortGapCost
import AFTD.Kb.Tcs.UlamCompleteOrderMeet
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamTriplePlan

/-!
# ulam_order_slice_expansion

Topic: combinatorics   Node: c8b55def79af

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Use the five-list result ulam_five_blocks on a triple and the colored gap matching of ulam_peel_matching on the full support. See state/campaigns/ulam_anticode_conjecture/thick-4048.md

For any fixed t≥3 and positive integer k there is M>0 independent of n with the following property. For a family F of permutations on n labels agreeing on t labels in order pairwise, consider two distinct orders p,w on a common set C of t labels. If fewer than n!/M extensions of w are missing in F, the number of omissions is at least k times the size of any subfamily of F extending p.
-/

set_option maxHeartbeats 1800000
open UDeepSlots UBound Finset
open scoped Classical
set_option maxHeartbeats 1600000
namespace UDeepSlots

lemma scale {m t n d : ℕ} (mt : 0 < m) (tp : 0 < t) (nd : t+d = n)
    (big : t+6*m*t ≤ n) : ∃ L, 0 < L ∧ n ≤ (t+12*m*t)*L ∧
      0 < d ∧ m ≤ d ∧ 2*m*(3*(t*L)) ≤ d := by
  let s := 6*m*t
  have sd : s ≤ d := by unfold s; omega
  have sp : 0 < s := by unfold s; positivity
  let L := d/s
  have lp : 0 < L := Nat.div_pos sd sp
  have le : s*L ≤ d := Nat.mul_div_le _ _
  have large : d < s*L+s := by
    have e := Nat.mod_add_div d s
    have r := Nat.mod_lt d sp
    unfold L
    omega
  have sm : m ≤ s := by
    have h := Nat.le_mul_of_pos_right (6*m) tp
    unfold s
    omega
  refine ⟨L,lp,?_,by omega,by omega,?_⟩
  · calc
      _ = t+d := nd.symm
      _ ≤ t*L+(s*L+s*L) := by
        have h := Nat.le_mul_of_pos_right t lp
        have g := Nat.le_mul_of_pos_right s lp
        omega
      _ = _ := by unfold s; ring
  rw [show 2*m*(3*(t*L)) = s*L by unfold s; ring]
  exact le

lemma gap_group {n s : ℕ} (C X : Pool n) (B : Fam n) (bn : B.Nonempty) :
    ∃ G ⊆ B, B.card ≤ (C.card+2)*G.card ∧
      ((∃ j ≤ C.card, ∀ a ∈ G, (gap a C X j).card ≤ s) ∨
       (∀ a ∈ G, ∀ i ≤ C.card, s ≤ (gap a C X i).card)) := by
  have find (a : Word n) : ∃ j ≤ C.card+1,
      (j ≤ C.card → (gap a C X j).card ≤ s) ∧
      (j = C.card+1 → ∀ i ≤ C.card, s ≤ (gap a C X i).card) := by
    by_cases ok : ∀ i ≤ C.card, s ≤ (gap a C X i).card
    · exact ⟨_,le_rfl,fun h => (Nat.not_succ_le_self _ h).elim,fun _ => ok⟩
    push Not at ok
    obtain ⟨i,le,lt⟩ := ok
    exact ⟨i,by omega,fun _ => lt.le,by omega⟩
  choose f le short long using find
  obtain ⟨j,hj,G,gb,_,sz,key⟩ := UBound.pin B bn f (range (C.card+2))
    (fun a _ => mem_range.mpr (by have := le a; omega)) (le_of_eq (card_range _))
  refine ⟨G,gb,sz,?_⟩
  by_cases small : j ≤ C.card
  · refine Or.inl ⟨j,small,?_⟩
    intro a ha
    rw [← key a ha]
    exact short a (by rwa [key _ ha])
  apply Or.inr
  intro a ha
  exact long a (by rw [key _ ha]; have := mem_range.mp hj; omega)

lemma not_full {n t : ℕ} (ht : 3 ≤ t) (w : Word n) (C : Pool n) (tc : C.card = t)
    (F : Fam n) (ha : Anti F (n-t)) (a : Word n) (af : a ∈ F) (bad : ¬ Same a w C) :
    0 < (cylinder w (univ \ C) \ F).card := by
  by_contra! no
  have all : cylinder w (univ \ C) ⊆ F := by
    intro x hx
    by_contra h
    exact no.not_gt (card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩)
  have inner : ∃ U ⊆ univ ∩ C, t ≤ U.card ∧ Same a w U := by
    apply UForced.restrict_order (by omega)
    intro b bw
    have bf : b ∈ F := all (mem_cylinder.mpr (by simpa using bw))
    obtain ⟨D,sub,sz,same⟩ := deletion a b univ
    have le := dist_of_lcs (ha a af b bf)
    have cn : C.card ≤ n := by simpa using card_le_univ C
    exact ⟨univ \ D,sdiff_subset,by
      rw [card_sdiff_of_subset sub,card_univ,Fintype.card_fin]; omega,same⟩
  obtain ⟨U,us,sz,co⟩ := inner
  have e := eq_of_subset_of_card_le (us.trans inter_subset_right) (tc.le.trans sz)
  exact bad (e ▸ co)

end UDeepSlots

theorem ulam_order_slice_expansion (t k : ℕ) (ht : 3 ≤ t) (hk : 0 < k) :
    ∃ M : ℕ, 0 < M ∧ ∀ {n : ℕ} (C : Pool n), C.card = t →
    ∀ (F B : Fam n) (p w : Word n), Anti F (n-t) → B ⊆ F → ¬ Same p w C →
    (∀ a ∈ B, Same a p C) →
    M*(cylinder w (univ \ C) \ F).card < n.factorial →
    k*B.card ≤ (cylinder w (univ \ C) \ F).card := by
  let K := k*(t+2)
  let m := 2*(t+1)*K
  let N := t+12*m*t
  have kp : 0 < K := by unfold K; positivity
  have mp : 0 < m := by unfold m; positivity
  obtain ⟨A,ap,rule⟩ := ulam_thick_expansion t K N ht kp (by unfold N; positivity)
  let u := t+6*m*t
  refine ⟨A+u.factorial,by positivity,?_⟩
  intro n C tc F B p w ha bf bad co small
  rcases B.eq_empty_or_nonempty with rfl|bn
  · simp
  obtain ⟨a,ab⟩ := bn
  let h := (cylinder w (univ \ C) \ F).card
  have hp : 0 < h := not_full ht w C tc F ha a (bf ab)
    (fun e => bad ((co _ ab).symm.trans e))
  have big : u ≤ n := by
    by_contra! tiny
    have le := Nat.factorial_le tiny.le
    have low := Nat.le_mul_of_pos_right (A+u.factorial) hp
    change (A+u.factorial)*h < n.factorial at small
    omega
  let X := univ \ C
  have xc : t + X.card = n := by
    unfold X
    rw [← tc, Nat.add_comm,card_sdiff_add_card_eq_card (subset_univ C),card_univ,Fintype.card_fin]
  obtain ⟨L,lp,nl,xp,xm,room⟩ := UDeepSlots.scale mp (by omega : 0 < t) xc big
  have dis : Disjoint C X := disjoint_left.mpr fun _ h hx => (mem_sdiff.mp hx).2 h
  have cov : C ∪ X = univ := by simp [X]
  obtain ⟨G,gb,sz,kind⟩ := gap_group (s:=3*(t*L)) C X B ⟨a,ab⟩
  have pay : K*G.card ≤ h := by
    rcases kind with ⟨j,jc,few⟩|long
    · have thin := ulam_short_gap_cost ht p w C X tc dis jc bad F G ha (gb.trans bf)
        (fun a ag => co a (gb ag)) few xp xm room
      rw [tc] at thin
      apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*(t+1))
      rwa [← Nat.mul_assoc]
    have enough : A*h < n.factorial := lt_of_le_of_lt
      (Nat.mul_le_mul_right h (Nat.le_add_right _ u.factorial)) small
    exact rule lp nl C X tc dis cov F G p w ha (gb.trans bf) bad
      (fun a ag => co a (gb ag)) (by rw [tc]; rw [tc] at long; exact long) enough
  rw [tc] at sz
  exact (Nat.mul_le_mul_left k sz).trans (by rw [← Nat.mul_assoc]; exact pay)
