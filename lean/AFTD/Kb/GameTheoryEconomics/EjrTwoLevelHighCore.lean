import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrDiscountedCompletion

/-!
# ejr_two_level_high_core

Topic: social_choice   Node: d34f9201409d

Provenance: helper lemma. OP-22, IN-3040. Sufficiency of the two budgets used in ejr_mixed_high_bases and ejr_two_level_block_pair, specializing the staged-credit method to size ratios and a voter subset. Tests 83838, 83958 and 84265.

Let A be any approval profile on n voters and m candidates, n positive. Let a and b be integers with 0 < a ≤ b. Let S be any voter subset and U and V any candidate sets with U contained in V. Write u and v for the numbers of candidates approved by a voter in U and V respectively. Require n|U| plus a times the number of voters in S with u=0 to be at most a|S|. Require n|V| plus a sum over the voters in S to be at most b|S|. The summand is max(a,b−va) if u=0, zero if u>0 and b<(v+1)a, and b−va otherwise. Require that each level-two a-cohesive group inside S has a voter approving at least two members of U, and that for every natural r with ra>b each level-r b-cohesive group inside S has a voter approving at least r members of V. Then there exist candidate sets W contained in L of sizes at most a|S|/n and b|S|/n respectively. Each level-r a-cohesive group inside S for r equal to one or two has a voter approving at least r members of W. Each level-r b-cohesive group inside S for any r≥1 has a voter approving at least r members of L.
-/

namespace EJRLevel
open Finset
variable {n m a b : ℕ}

private def hit (A : Fin n → Finset (Fin m)) (V : Finset (Fin m)) (i : Fin n) := (A i ∩ V).card

private def hold (a b u v : ℕ) : ℕ :=
  if u = 0 then max a (b-v*a) else if b < (v+1)*a then 0 else b-v*a

private def bank (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (U V : Finset (Fin m)) := ∑ i ∈ S, hold a b (hit A U i) (hit A V i)

private def zeroes (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) (U : Finset (Fin m)) :=
  S.filter fun i => hit A U i = 0

private def meets (A : Fin n → Finset (Fin m)) (b r : ℕ) (S : Finset (Fin n))
    (V : Finset (Fin m)) :=
  ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ hit A V i

private def high (A : Fin n → Finset (Fin m)) (a b : ℕ) (S : Finset (Fin n))
    (V : Finset (Fin m)) := ∀ r, b < r*a → meets A b r S V

private lemma more (A : Fin n → Finset (Fin m)) {U V : Finset (Fin m)} (h : U ⊆ V) (i : Fin n) :
    hit A U i ≤ hit A V i := card_le_card (inter_subset_inter_left h)

private lemma cheaper {u v u' v' : ℕ} (h : u ≤ u') (k : v ≤ v') :
    hold a b u' v' ≤ hold a b u v := by
  have l := Nat.mul_le_mul_right a k
  have j := Nat.mul_le_mul_right a (show v+1 ≤ v'+1 by omega)
  unfold hold
  split_ifs <;> omega

private lemma finishGain {u v w : ℕ} (hu : 0 < u) (hw : v < w) :
    hold a b u w + a ≤ hold a b 0 v := by
  have inc := Nat.mul_le_mul_right a (show v + 1 ≤ w from hw)
  rw [Nat.add_mul, one_mul] at inc
  unfold hold
  split_ifs <;> omega

private lemma finishBuy (A : Fin n → Finset (Fin m)) (S G : Finset (Fin n))
    (U V : Finset (Fin m)) (c : Fin m) (gs : G ⊆ S) (hc : ∀ i ∈ G, c ∈ A i)
    (miss : ∀ i ∈ G, hit A U i = 0) (sz : n ≤ G.card*a)
    (late : V.card*n + bank A a b S U V ≤ S.card*b) :
    (insert c V).card*n + bank A a b S (insert c U) (insert c V) ≤ S.card*b := by
  classical
  by_cases hin : c ∈ V
  · rw [insert_eq_of_mem hin]
    apply le_trans _ late
    apply Nat.add_le_add_left
    unfold bank
    apply sum_le_sum
    intro i _
    exact cheaper (more A (subset_insert c U) i) le_rfl
  have drop : bank A a b S (insert c U) (insert c V) + G.card*a ≤ bank A a b S U V := by
    have eq : (∑ i ∈ S, if i ∈ G then a else 0) = G.card*a := by
      rw [← sum_filter, filter_mem_eq_of_subset gs, sum_const, smul_eq_mul]
    unfold bank
    rw [← eq, ← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases hi : i ∈ G
    · rw [if_pos hi, miss i hi]
      have hu : 0 < hit A (insert c U) i :=
        card_pos.mpr ⟨c, mem_inter.mpr ⟨hc i hi, mem_insert_self ..⟩⟩
      have hv : hit A V i < hit A (insert c V) i := by
        unfold hit
        rw [inter_insert_of_mem (hc i hi),
          card_insert_of_notMem (fun h => hin (mem_inter.mp h).2)]
        omega
      exact finishGain hu hv
    · rw [if_neg hi, add_zero]
      exact cheaper (more A (subset_insert c U) i) (more A (subset_insert c V) i)
  rw [card_insert_of_notMem hin, Nat.add_mul, one_mul]
  omega

set_option maxHeartbeats 900000 in
private lemma finishEarly (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (S : Finset (Fin n)) (U V : Finset (Fin m)) (uv : U ⊆ V)
    (early : U.card*n + (zeroes A S U).card*a ≤ S.card*a)
    (late : V.card*n + bank A a b S U V ≤ S.card*b) :
    ∃ W P : Finset (Fin m), U ⊆ W ∧ V ⊆ P ∧ W ⊆ P ∧ W.card*n ≤ S.card*a ∧
      P.card*n + bank A a b S W P ≤ S.card*b ∧ meets A a 1 S W := by
  classical
  suffices grow : ∀ d : ℕ, ∀ U V : Finset (Fin m), (zeroes A S U).card ≤ d → U ⊆ V →
      U.card*n + (zeroes A S U).card*a ≤ S.card*a →
      V.card*n + bank A a b S U V ≤ S.card*b →
      ∃ W P : Finset (Fin m), U ⊆ W ∧ V ⊆ P ∧ W ⊆ P ∧ W.card*n ≤ S.card*a ∧
        P.card*n + bank A a b S W P ≤ S.card*b ∧ meets A a 1 S W by
    exact grow _ U V le_rfl uv early late
  clear early late uv U V
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro U V bound uv early late
    by_cases done : meets A a 1 S U
    · exact ⟨U,V,Subset.rfl,Subset.rfl,uv,by omega,late,done⟩
    unfold meets at done
    push Not at done
    obtain ⟨G,gs,co,bad⟩ := done
    have miss : ∀ i ∈ G, hit A U i = 0 := fun i hi => by have := bad i hi; omega
    have sz : n ≤ G.card*a := by simpa only [one_mul] using co.1
    have pos : 0 < G.card := by
      by_contra! hz
      rw [show G.card = 0 by omega, zero_mul] at sz
      omega
    obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (univ.filter fun c => ∀ i ∈ G, c ∈ A i).card
      from co.2)
    have common := (mem_filter.mp hc).2
    have old : G ⊆ zeroes A S U := fun i hi => mem_filter.mpr ⟨gs hi, miss i hi⟩
    have cut : zeroes A S (insert c U) ⊆ zeroes A S U \ G := by
      intro i hi
      obtain ⟨hs,empty⟩ := mem_filter.mp hi
      have mono := more A (subset_insert c U) i
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨hs,by omega⟩,?_⟩
      intro hg
      have touch : 0 < hit A (insert c U) i :=
        card_pos.mpr ⟨c,mem_inter.mpr ⟨common i hg,mem_insert_self ..⟩⟩
      omega
    have drop : (zeroes A S (insert c U)).card + G.card ≤ (zeroes A S U).card := by
      have h := card_le_card cut
      have j := card_sdiff_add_card_eq_card old
      omega
    have next : (insert c U).card*n + (zeroes A S (insert c U)).card*a ≤ S.card*a := by
      have h := Nat.mul_le_mul_right a drop
      have j := Nat.mul_le_mul_right n (card_insert_le c U)
      rw [Nat.add_mul] at h
      rw [Nat.add_mul, one_mul] at j
      omega
    obtain ⟨W,P,uw,vp,wp,wc,pc,good⟩ :=
      ih (zeroes A S (insert c U)).card (by omega) (insert c U) (insert c V) le_rfl
        (insert_subset_insert c uv) next (finishBuy A S G U V c gs common miss sz late)
    exact ⟨W,P,(subset_insert c U).trans uw,(subset_insert c V).trans vp,wp,wc,pc,good⟩

private lemma finishQuota {r u v g : ℕ} (hr : 1 ≤ r) (low : r*a ≤ b)
    (mass : r*n ≤ g*b) : r*n ≤ v*n + hold a b u v * g := by
  by_cases paid : r ≤ v
  · exact (Nat.mul_le_mul_right n paid).trans (Nat.le_add_right _ _)
  have enough := (Nat.mul_le_mul_right a (show v+1 ≤ r by omega)).trans low
  have credit : b ≤ hold a b u v + v*a := by
    unfold hold
    split_ifs <;> omega
  have prod : r*b ≤ r*hold a b u v + v*b := by
    calc
      r*b ≤ r*(hold a b u v + v*a) := Nat.mul_le_mul_left r credit
      _ = r*hold a b u v + v*(r*a) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left v low) _
  let w := r-v
  have eq : r = v+w := by unfold w; omega
  have cost : w*b ≤ r*hold a b u v := by
    have mulEq : r*b = v*b + w*b := by rw [eq, Nat.add_mul]
    omega
  have h : w*n ≤ hold a b u v * g := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < r from hr)
    calc
      w*n*r = (r*n)*w := by ring
      _ ≤ (g*b)*w := Nat.mul_le_mul_right w mass
      _ = (w*b)*g := by ring
      _ ≤ (r*hold a b u v)*g := Nat.mul_le_mul_right g cost
      _ = _ := by ring
  rw [eq, Nat.add_mul]
  exact Nat.add_le_add_left h _

-- Apply discounted completion only to levels whose proportional cost is at most b.
set_option maxHeartbeats 1500000 in
private lemma finishLate (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (S : Finset (Fin n)) (U V : Finset (Fin m))
    (late : V.card*n + bank A a b S U V ≤ S.card*b) :
    ∃ L : Finset (Fin m), V ⊆ L ∧ L.card*n ≤ S.card*b ∧
      ∀ r, 1 ≤ r → r*a ≤ b → meets A b r S L := by
  classical
  let cash (i : Fin n) := if i ∈ S then hold a b (hit A U i) (hit A V i) else 0
  let p (i : Fin n) : ℚ := (cash i : ℚ) / n
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have p0 : ∀ i, 0 ≤ p i := by intro i; unfold p; positivity
  have paid (i : Fin n) : p i * n = (cash i : ℚ) := div_mul_cancel₀ _ hnq.ne'
  have total : (∑ i, p i) * n = (bank A a b S U V : ℚ) := by
    have eq : (∑ i, cash i) = bank A a b S U V := by
      unfold cash bank
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [sum_mul, ← eq, Nat.cast_sum]
    exact sum_congr rfl (fun i _ => paid i)
  have afford (r : ℕ) (hr : 1 ≤ r) (low : r*a ≤ b) (G : Finset (Fin n))
      (gs : G ⊆ S) (co : is_ejr_cohesive_group A b r G) (i : Fin n) (hi : i ∈ G) :
      (r : ℚ) ≤ ((A i ∩ V).card : ℚ) + p i * G.card := by
    have bound : r*n ≤ (A i ∩ V).card*n + cash i * G.card := by
      unfold cash
      rw [if_pos (gs hi)]
      exact finishQuota hr low co.1
    apply le_of_mul_le_mul_right _ hnq
    calc
      (r : ℚ) * n ≤ ((A i ∩ V).card : ℚ)*n + (cash i : ℚ)*G.card := by
        exact_mod_cast bound
      _ = (((A i ∩ V).card : ℚ) + p i * G.card)*n := by rw [← paid i]; ring
  let common (G : Finset (Fin n)) :=
    univ.filter fun c => ∀ i ∈ G, c ∈ A i
  let kept (G : Finset (Fin n)) := (common G ∩ V).card
  let B (i : Fin n) := A i \ V
  let needs (k d : ℕ) (G : Finset (Fin n)) :=
    1 ≤ d ∧ G ⊆ S ∧ (k+d)*a ≤ b ∧ is_ejr_cohesive_group A b (k+d) G ∧ kept G = k
  let bonus (k _d : ℕ) (i : Fin n) := (A i ∩ V).card - k
  have occupied (r : ℕ) (hr : 1 ≤ r) (G : Finset (Fin n))
      (co : is_ejr_cohesive_group A b r G) : G.Nonempty := by
    apply card_pos.mp
    have big : r*n ≤ G.card*b := co.1
    by_contra bad
    rw [show G.card = 0 by omega, zero_mul] at big
    exact (Nat.mul_pos hr hn).not_ge big
  have already (G : Finset (Fin n)) (i : Fin n) (hi : i ∈ G) :
      kept G ≤ (A i ∩ V).card := by
    apply card_le_card
    intro c hc
    obtain ⟨hall,hv⟩ := mem_inter.mp hc
    exact mem_inter.mpr ⟨(mem_filter.mp hall).2 i hi,hv⟩
  have valid (k d : ℕ) (G : Finset (Fin n)) (req : needs k d G) :
      G.Nonempty ∧ d ≤ (univ.filter fun c => ∀ i ∈ G, c ∈ B i).card := by
    obtain ⟨hd,_,_,co,hk⟩ := req
    refine ⟨occupied (k+d) (by omega) G co,?_⟩
    have sub : common G \ V ⊆ univ.filter fun c => ∀ i ∈ G, c ∈ B i := by
      intro c hc
      obtain ⟨hall,out⟩ := mem_sdiff.mp hc
      exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
        mem_sdiff.mpr ⟨(mem_filter.mp hall).2 i hi,out⟩⟩
    have allc : k+d ≤ (common G).card := co.2
    have splitCard : (common G \ V).card + kept G = (common G).card :=
      card_sdiff_add_card_inter (common G) V
    exact (show d ≤ (common G \ V).card by omega).trans (card_le_card sub)
  have price (k d : ℕ) (G : Finset (Fin n)) (req : needs k d G) (i : Fin n) (hi : i ∈ G) :
      (d : ℚ) ≤ (bonus k d i : ℚ) + p i * G.card := by
    obtain ⟨hd,gs,low,co,hk⟩ := req
    have bound := afford (k+d) (by omega) low G gs co i hi
    have prev : k ≤ (A i ∩ V).card := hk.ge.trans (already G i hi)
    rw [Nat.cast_add] at bound
    change (d : ℚ) ≤ (((A i ∩ V).card - k : ℕ) : ℚ) + p i * G.card
    rw [Nat.cast_sub prev]
    linarith only [bound]
  obtain ⟨W,cost,ok⟩ := ejr_discounted_completion B needs bonus p p0 valid price
  have extV : V ⊆ V ∪ W := subset_union_left
  refine ⟨V ∪ W,extV,?_,?_⟩
  · have wc : W.card*n ≤ bank A a b S U V := by
      have h := (mul_le_mul_of_nonneg_right cost hnq.le).trans_eq total
      exact_mod_cast h
    have sz := Nat.mul_le_mul_right n (card_union_le V W)
    rw [Nat.add_mul] at sz
    omega
  intro r hr low G gs co
  by_cases done : r ≤ kept G
  · obtain ⟨i,hi⟩ := occupied r hr G co
    exact ⟨i,hi,(done.trans (already G i hi)).trans (more A extV i)⟩
  have req : needs (kept G) (r - kept G) G := by
    refine ⟨by omega,gs,?_,?_,rfl⟩
    · rw [show kept G + (r - kept G) = r by omega]
      exact low
    · rw [show kept G + (r - kept G) = r by omega]
      exact co
  obtain ⟨i,hi,got⟩ := ok (kept G) (r - kept G) G req
  refine ⟨i,hi,?_⟩
  have dis : Disjoint (B i ∩ W) (A i ∩ V) := by
    rw [disjoint_left]
    intro c hc hv
    exact (mem_sdiff.mp (mem_inter.mp hc).1).2 (mem_inter.mp hv).2
  have count : (B i ∩ W).card + (A i ∩ V).card ≤ (A i ∩ (V ∪ W)).card := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    intro c hc
    rcases mem_union.mp hc with hw|hv
    · obtain ⟨hb,hw⟩ := mem_inter.mp hw
      exact mem_inter.mpr ⟨(mem_sdiff.mp hb).1,mem_union.mpr (Or.inr hw)⟩
    · obtain ⟨ha,hv⟩ := mem_inter.mp hv
      exact mem_inter.mpr ⟨ha,extV hv⟩
  have prev := already G i hi
  change r - kept G ≤ (B i ∩ W).card + ((A i ∩ V).card - kept G) at got
  change r ≤ (A i ∩ (V ∪ W)).card
  omega

private lemma finish (A : Fin n → Finset (Fin m)) (hn : 0 < n) (_ha : 0 < a) (_ab : a ≤ b)
    (S : Finset (Fin n)) (U V : Finset (Fin m)) (uv : U ⊆ V)
    (early : U.card*n + (zeroes A S U).card*a ≤ S.card*a)
    (late : V.card*n + bank A a b S U V ≤ S.card*b)
    (two : meets A a 2 S U) (top : high A a b S V) :
    ∃ W L : Finset (Fin m), W ⊆ L ∧ W.card*n ≤ S.card*a ∧ L.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ W).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ L).card) := by
  obtain ⟨W,P,uw,vp,wp,wc,pc,one⟩ := finishEarly A hn S U V uv early late
  obtain ⟨L,pl,lc,low⟩ := finishLate A hn S W P pc
  refine ⟨W,L,wp.trans pl,wc,lc,?_,?_⟩
  · intro r hr hu G gs co
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl
    · exact one G gs co
    obtain ⟨i,hi,sat⟩ := two G gs co
    exact ⟨i,hi,sat.trans (more A uw i)⟩
  · intro r hr G gs co
    by_cases small : r*a ≤ b
    · exact low r hr small G gs co
    obtain ⟨i,hi,sat⟩ := top r (lt_of_not_ge small) G gs co
    exact ⟨i,hi,sat.trans (more A (vp.trans pl) i)⟩
end EJRLevel

theorem ejr_two_level_high_core {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (ab : a ≤ b)
    (S : Finset (Fin n)) (U V : Finset (Fin m)) (uv : U ⊆ V)
    (early : U.card*n + (S.filter fun i => (A i ∩ U).card = 0).card*a ≤ S.card*a)
    (late : V.card*n + (∑ i ∈ S,
      let u := (A i ∩ U).card
      let v := (A i ∩ V).card
      if u = 0 then max a (b-v*a) else if b < (v+1)*a then 0 else b-v*a) ≤ S.card*b)
    (two : ∀ G ⊆ S, is_ejr_cohesive_group A a 2 G → ∃ i ∈ G, 2 ≤ (A i ∩ U).card)
    (top : ∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G →
      ∃ i ∈ G, r ≤ (A i ∩ V).card) :
    ∃ W L : Finset (Fin m), W ⊆ L ∧ W.card*n ≤ S.card*a ∧ L.card*n ≤ S.card*b ∧
      (∀ r, 1 ≤ r → r ≤ 2 → ∀ G ⊆ S, is_ejr_cohesive_group A a r G →
        ∃ i ∈ G, r ≤ (A i ∩ W).card) ∧
      (∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ L).card) := by
  exact EJRLevel.finish A hn ha ab S U V uv early late two top
