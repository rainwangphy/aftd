import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores

/-!
# ejr_ranking_of_staged_credits

Topic: social_choice   Node: f23472801fe8

Provenance: original. Related work: OP-22, arXiv:2007.01795 Q2. Compare arXiv:2302.01989 Propositions 7 and 8 for single-size pricing and two adjacent sizes. Uses the largest unmet level from ejr_completion_from_pooled_reserve with a new bound simultaneously outside every possible future base. Experiments 83823, 83825, 83826 test the certificate and apply it to ejr_forced_witness_switch and the ordered-pair example 83645. In 83829 the same certificate uses bases of sizes 49 and 81 in the disjoint-pair obstruction 83740.

For a nonempty electorate with approval sets A on m candidates let P designate any requested sizes. Suppose B(k) are nested provisional candidate sets and voters have nonnegative nondecreasing rational credits q(k,i). At every k up to m suppose the size of B(k) plus the sum of credits q(k+1,i) is strictly below k+1. For every requested k up to m and every k-cohesive group of positive level r with no member reaching r approvals in B(k), let d be each member’s deficit from r. Sum q(k+1,i)/d over members, capping each summand with d at least two at (q(k+1,i)−q(k,i))/(d−1). Suppose every such sum reaches one. Then some ranking gives an EJR committee at each requested prefix size up to m.
-/

namespace EJRWallet
open Finset
variable {n m : ℕ}

private def wallet (A : Fin n → Finset (Fin m)) (W T : Finset (Fin m))
    (p : Fin n → ℚ) : ℚ :=
  ∑ i, if (A i ∩ (W \ T)).Nonempty then p i else 0

private def hits (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m)) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G → ∃ i ∈ G, r ≤ (A i ∩ W).card

private def money (A : Fin n → Finset (Fin m)) (k : ℕ) (W : Finset (Fin m))
    (q : Fin n → ℚ) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
    (∀ i ∈ G, (A i ∩ W).card < r) →
    1 ≤ ∑ i ∈ G, q i / ((r - (A i ∩ W).card : ℕ) : ℚ)

private def rate (q p : ℚ) (d : ℕ) : ℚ :=
  if 2 ≤ d then min (q / d) ((q - p) / ((d - 1 : ℕ) : ℚ)) else q / d

private def safe (A : Fin n → Finset (Fin m)) (k : ℕ) (B : Finset (Fin m))
    (p q : Fin n → ℚ) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
    (∀ i ∈ G, (A i ∩ B).card < r) →
    1 ≤ ∑ i ∈ G, rate (q i) (p i) (r - (A i ∩ B).card)

private def paid (A : Fin n → Finset (Fin m)) (B W : Finset (Fin m))
    (p : Fin n → ℚ) : Prop :=
  ∀ T, B ⊆ T → ((W \ T).card : ℚ) ≤ wallet A W T p

end EJRWallet

namespace EJRWallet
open Finset
variable {n m : ℕ}

set_option maxHeartbeats 2200000 in
private theorem fill (A : Fin n → Finset (Fin m)) (k : ℕ)
    (hn : 0 < n) (W : Finset (Fin m)) (q : Fin n → ℚ)
    (q0 : ∀ i, 0 ≤ q i) (fund : money A k W q) :
    ∃ V, W ⊆ V ∧ hits A k V ∧ ∀ T : Finset (Fin m),
      ((V \ T).card : ℚ) ≤ ((W \ T).card : ℚ) + wallet A V T q := by
  classical
  suffices grow : ∀ d : ℕ, ∀ (S : Finset (Fin m)) (p : Fin n → ℚ),
      m - S.card = d → (∀ i, 0 ≤ p i) → money A k S p →
      ∃ V, S ⊆ V ∧ hits A k V ∧ ∀ T : Finset (Fin m),
        ((V \ T).card : ℚ) ≤ ((S \ T).card : ℚ) + wallet A V T p by
    exact grow (m - W.card) W q rfl q0 fund
  clear fund q0 q W
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W q dim q0 fund
    let Active := fun (l : ℕ) (G : Finset (Fin n)) =>
      1 ≤ l ∧ is_ejr_cohesive_group A k l G ∧ ∀ i ∈ G, (A i ∩ W).card < l
    let levels := (range (m+1)).filter fun l => ∃ G, Active l G
    have inL (l) (G) (a : Active l G) : l ∈ levels := by
      have le := a.2.1.2.trans (card_le_univ _)
      rw [Fintype.card_fin] at le
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),G,a⟩
    by_cases h : levels.Nonempty
    · let l := levels.max' h
      obtain ⟨G,one,co,low⟩ : ∃ G, Active l G := (mem_filter.mp (max'_mem levels h)).2
      have hg : G.Nonempty := card_pos.mp (by
        have := lt_of_lt_of_le (Nat.mul_pos one hn) co.1
        by_contra! bad
        simp [show G.card = 0 by omega] at this)
      have pick : ∃ c, c ∉ W ∧ ∀ i ∈ G, c ∈ A i := by
        by_contra! no
        obtain ⟨i,hi⟩ := hg
        apply (low i hi).not_ge
        refine co.2.trans (card_le_card ?_)
        intro c hc
        have a := (mem_filter.mp hc).2
        refine mem_inter.mpr ⟨a i hi,?_⟩
        by_contra miss
        obtain ⟨j,hj,notin⟩ := no c miss
        exact notin (a j hj)
      obtain ⟨c,miss,all⟩ := pick
      let price (i : Fin n) := if i ∈ G then q i / ((l - (A i ∩ W).card : ℕ) : ℚ) else 0
      let next (i : Fin n) := q i - price i
      have cover (i : Fin n) : 0 ≤ next i := by
        unfold next price
        split
        · rename_i hi
          have a := low i hi
          apply sub_nonneg.mpr
          exact div_le_self (q0 _) (by exact_mod_cast (show 1 ≤ l - (A i ∩ W).card by omega))
        · simpa using q0 i
      have moved : money A k (insert c W) next := by
        intro r hr H hco hlow
        have old (j) (hj : j ∈ H) : (A j ∩ W).card < r :=
          lt_of_le_of_lt (card_le_card (inter_subset_inter_left (subset_insert c W))) (hlow j hj)
        have rl : r ≤ l := le_max' levels r (inL r H ⟨hr,hco,old⟩)
        apply (fund r hr H hco old).trans
        apply sum_le_sum
        intro i hi
        let x := (A i ∩ W).card
        let y := (A i ∩ insert c W).card
        have xy : x ≤ y := card_le_card (inter_subset_inter_left (subset_insert c W))
        have yr : y < r := hlow i hi
        have h₁ : (0 : ℚ) < ((r-x : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-x by omega)
        have h₂ : (0 : ℚ) < ((r-y : ℕ) : ℚ) := by exact_mod_cast (show 0 < r-y by omega)
        change q i / ((r-x : ℕ) : ℚ) ≤ next i / ((r-y : ℕ) : ℚ)
        by_cases g : i ∈ G
        · have step : y = x+1 := by
            unfold y x
            rw [inter_insert_of_mem (all i g),card_insert_of_notMem (fun e => miss (mem_inter.mp e).2)]
          have eq : ((r-x : ℕ) : ℚ) = ((r-y : ℕ) : ℚ)+1 :=
            by exact_mod_cast (show r-x = r-y+1 by omega)
          have d : ((r-x : ℕ) : ℚ) ≤ ((l-x : ℕ) : ℚ) := by
            exact_mod_cast (show r-x ≤ l-x by omega)
          have v : (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ) ≤ q i := by
            rw [div_mul_eq_mul_div]
            exact (div_le_iff₀ (h₁.trans_le d)).mpr (mul_le_mul_of_nonneg_left d (q0 _))
          rw [div_le_div_iff₀ h₁ h₂]
          unfold next price
          rw [if_pos g,sub_mul]
          change q i * ((r-y : ℕ) : ℚ) ≤ q i * ((r-x : ℕ) : ℚ) -
            (q i / ((l-x : ℕ) : ℚ)) * ((r-x : ℕ) : ℚ)
          rw [eq] at v ⊢
          linarith only [v]
        · unfold next price
          rw [if_neg g,sub_zero]
          exact div_le_div_of_nonneg_left (q0 i) h₂
            (by exact_mod_cast (show r-y ≤ r-x by omega))
      have smaller : m - (insert c W).card < d := by
        have bound := card_le_univ (insert c W)
        rw [Fintype.card_fin,card_insert_of_notMem miss] at bound
        rw [card_insert_of_notMem miss]
        omega
      obtain ⟨V,sub,ok,cost⟩ := ih _ smaller (insert c W) next rfl cover moved
      refine ⟨V,(subset_insert c W).trans sub,ok,?_⟩
      intro T
      have cut := cost T
      have debit : wallet A V T q = wallet A V T next + wallet A V T price := by
        unfold wallet
        rw [← sum_add_distrib]
        refine sum_congr rfl ?_
        intro i _
        unfold next
        split_ifs <;> ring
      rw [debit]
      by_cases ct : c ∈ T
      · rw [insert_sdiff_of_mem W ct] at cut
        have pos : 0 ≤ wallet A V T price := by
          unfold wallet
          apply sum_nonneg
          intro i _
          split
          · unfold price
            split
            · exact div_nonneg (q0 i) (by positivity)
            · exact le_rfl
          · exact le_rfl
        linarith only [cut,pos]
      · have full : wallet A V T price = ∑ i, price i := by
          unfold wallet
          refine sum_congr rfl ?_
          intro i _
          by_cases ig : i ∈ G
          · have yes : (A i ∩ (V \ T)).Nonempty :=
              ⟨c,mem_inter.mpr ⟨all i ig,mem_sdiff.mpr
                ⟨sub (mem_insert_self ..),ct⟩⟩⟩
            exact if_pos yes
          · simp [price,ig]
        have payment : 1 ≤ ∑ i, price i := by
          unfold price
          rw [← sum_filter]
          simpa using fund l one G co low
        have out : c ∉ W \ T := fun hc => miss (mem_sdiff.mp hc).1
        rw [insert_sdiff_of_notMem W ct,card_insert_of_notMem out,
          Nat.cast_add,Nat.cast_one] at cut
        rw [full]
        linarith only [cut,payment]
    · refine ⟨W,Subset.rfl,?_,?_⟩
      · intro r hr G co
        by_contra! low
        exact h ⟨r,inL r G ⟨hr,co,low⟩⟩
      · intro T
        apply le_add_of_nonneg_right
        unfold wallet
        apply sum_nonneg
        intro i _
        split
        · exact q0 i
        · exact le_rfl
end EJRWallet

namespace EJRWallet
open Finset
variable {n m : ℕ}

set_option maxHeartbeats 1600000 in
private theorem step (A : Fin n → Finset (Fin m)) (k : ℕ)
    (hn : 0 < n) (B W : Finset (Fin m)) (p q : Fin n → ℚ)
    (p0 : ∀ i, 0 ≤ p i) (pq : ∀ i, p i ≤ q i)
    (old : paid A B W p) (fund : safe A k B p q) :
    ∃ V, W ⊆ V ∧ hits A k V ∧ paid A B V q := by
  classical
  let X := W ∪ B
  let z : Fin n → ℚ := fun i =>
    q i - (if (A i ∩ (W \ B)).Nonempty then p i else 0)
  have hWX : W ⊆ X := fun _ hw => mem_union.mpr (Or.inl hw)
  have hBX : B ⊆ X := fun _ hb => mem_union.mpr (Or.inr hb)
  have q0 (i : Fin n) : 0 ≤ q i := (p0 i).trans (pq i)
  have z0 (i : Fin n) : 0 ≤ z i := by
    dsimp only [z]
    apply sub_nonneg.mpr
    split_ifs
    · exact pq i
    · exact q0 i
  have zq (i : Fin n) : z i ≤ q i := by
    dsimp only [z]
    apply sub_le_self
    split_ifs
    · exact p0 i
    · exact le_rfl
  have cover : money A k X z := by
    intro r hr G hc unmet
    have sub (i : Fin n) : A i ∩ B ⊆ A i ∩ X := inter_subset_inter_left hBX
    have below (i : Fin n) (hi : i ∈ G) : (A i ∩ B).card < r :=
      lt_of_le_of_lt (card_le_card (sub i)) (unmet i hi)
    refine (fund r hr G hc below).trans (sum_le_sum ?_)
    intro i hi
    have hu := unmet i hi
    have hd : (0 : ℚ) < ((r - (A i ∩ X).card : ℕ) : ℚ) := by
      exact_mod_cast Nat.sub_pos_of_lt hu
    by_cases h : (A i ∩ (W \ B)).Nonempty
    · have more : (A i ∩ B).card < (A i ∩ X).card := by
        obtain ⟨c,hc⟩ := h
        obtain ⟨ha,hw⟩ := mem_inter.mp hc
        obtain ⟨hw,hb⟩ := mem_sdiff.mp hw
        have hx : c ∈ A i ∩ X := mem_inter.mpr ⟨ha,hWX hw⟩
        exact card_lt_card ⟨sub i,fun rev => hb (mem_inter.mp (rev hx)).2⟩
      have two : 2 ≤ r - (A i ∩ B).card := by omega
      dsimp only [z]
      rw [rate,if_pos two,if_pos h]
      refine (min_le_right _ _).trans
        (div_le_div_of_nonneg_left (sub_nonneg.mpr (pq i)) hd ?_)
      exact_mod_cast (show r - (A i ∩ X).card ≤ r - (A i ∩ B).card - 1 by omega)
    · have basic : rate (q i) (p i) (r - (A i ∩ B).card) ≤
          q i / ((r - (A i ∩ B).card : ℕ) : ℚ) := by
        unfold rate
        split_ifs
        · exact min_le_left _ _
        · exact le_rfl
      dsimp only [z]
      rw [if_neg h,sub_zero]
      refine basic.trans (div_le_div_of_nonneg_left (q0 i) hd ?_)
      exact_mod_cast Nat.sub_le_sub_left (card_le_card (sub i)) r
  obtain ⟨V,hXV,ok,cost⟩ := fill A k hn X z z0 cover
  have hWV : W ⊆ V := hWX.trans hXV
  refine ⟨V,hWV,ok,?_⟩
  intro T hBT
  have eq : X \ T = W \ T := by
    ext c
    simp only [X,mem_sdiff,mem_union]
    constructor
    · rintro ⟨hc,ht⟩
      exact ⟨hc.resolve_right (fun hb => ht (hBT hb)),ht⟩
    · rintro ⟨hw,ht⟩
      exact ⟨Or.inl hw,ht⟩
  have bound := cost T
  rw [eq] at bound
  calc
    ((V \ T).card : ℚ) ≤ ((W \ T).card : ℚ) + wallet A V T z := bound
    _ ≤ wallet A W T p + wallet A V T z := add_le_add (old T hBT) le_rfl
    _ ≤ wallet A V T q := by
      unfold wallet
      rw [← sum_add_distrib]
      refine sum_le_sum ?_
      intro i _
      by_cases hw : (A i ∩ (W \ T)).Nonempty
      · obtain ⟨c,hc⟩ := hw
        obtain ⟨ha,hs⟩ := mem_inter.mp hc
        obtain ⟨hwc,ht⟩ := mem_sdiff.mp hs
        have hw : (A i ∩ (W \ T)).Nonempty := ⟨c,hc⟩
        have hb : (A i ∩ (W \ B)).Nonempty :=
          ⟨c,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨hwc,fun h => ht (hBT h)⟩⟩⟩
        have hv : (A i ∩ (V \ T)).Nonempty :=
          ⟨c,mem_inter.mpr ⟨ha,mem_sdiff.mpr ⟨hWV hwc,ht⟩⟩⟩
        dsimp only [z]
        simp only [if_pos hw,if_pos hv,if_pos hb]
        exact le_of_eq (by ring)
      · rw [if_neg hw,zero_add]
        split_ifs
        · exact zq i
        · exact le_rfl
end EJRWallet

namespace EJRWallet
open Finset
variable {n m : ℕ}

set_option maxHeartbeats 1800000 in
private theorem chain (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (P : ℕ → Prop) (B : ℕ → Finset (Fin m)) (mon : Monotone B)
    (q : ℕ → Fin n → ℚ) (pos : ∀ k i, 0 ≤ q k i)
    (inc : ∀ k i, q k i ≤ q (k+1) i)
    (budget : ∀ k, k ≤ m → (∑ i, q (k+1) i) + (B k).card < (k : ℚ) + 1)
    (fund : ∀ k, k ≤ m → P k → safe A k (B k) (q k) (q (k+1))) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  classical
  have advance (k : ℕ) (W : Finset (Fin m)) (old : paid A (B k) W (q k)) :
      ∃ V, W ⊆ V ∧ paid A (B k) V (q (k+1)) ∧
        (k ≤ m → V.card ≤ k ∧ (P k → hits A k V)) := by
    have buy : ∃ V, W ⊆ V ∧ paid A (B k) V (q (k+1)) ∧
        (k ≤ m → P k → hits A k V) := by
      by_cases req : k ≤ m ∧ P k
      · obtain ⟨V,sub,sat,ok⟩ :=
          step A k hn (B k) W (q k) (q (k+1)) (pos k) (inc k) old (fund k req.1 req.2)
        exact ⟨V,sub,ok,fun _ _ => sat⟩
      · refine ⟨W,Subset.rfl,?_,fun km pk => (req ⟨km,pk⟩).elim⟩
        intro T bt
        apply (old T bt).trans
        unfold wallet
        apply sum_le_sum
        intro i _
        split
        · exact inc k i
        · exact le_rfl
    obtain ⟨V,sub,ok,sat⟩ := buy
    refine ⟨V,sub,ok,?_⟩
    intro km
    refine ⟨?_,sat km⟩
    have cap : ((V \ B k).card : ℚ) ≤ ∑ i, q (k+1) i := by
      apply (ok (B k) Subset.rfl).trans
      unfold wallet
      apply sum_le_sum
      intro i _
      split
      · exact le_rfl
      · exact pos (k+1) i
    have size : V.card ≤ (V \ B k).card + (B k).card := by
      calc
        _ = (V \ B k).card + (V ∩ B k).card := (card_sdiff_add_card_inter V (B k)).symm
        _ ≤ _ := Nat.add_le_add le_rfl (card_le_card inter_subset_right)
    have sizeQ : (V.card : ℚ) ≤ ((V \ B k).card : ℚ) + (B k).card := by
      exact_mod_cast size
    have lt : (V.card : ℚ) < (k : ℚ) + 1 := by
      linarith only [sizeQ,cap,budget k km]
    have ltN : V.card < k+1 := by exact_mod_cast lt
    exact Nat.le_of_lt_succ ltN
  have build (t : ℕ) : ∃ U : ℕ → Finset (Fin m), Monotone U ∧
      paid A (B t) (U t) (q (t+1)) ∧
      ∀ k, k ≤ t → k ≤ m → (U k).card ≤ k ∧ (P k → hits A k (U k)) := by
    induction t with
    | zero =>
      have old : paid A (B 0) ∅ (q 0) := by
        intro T _
        simp [wallet]
      obtain ⟨V,_,ok,sat⟩ := advance 0 ∅ old
      refine ⟨fun _ => V,fun _ _ _ => Subset.rfl,ok,?_⟩
      intro k hk
      have eq : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      exact sat
    | succ t ih =>
      obtain ⟨U,up,ok,sat⟩ := ih
      have old : paid A (B (t+1)) (U t) (q (t+1)) := by
        intro T bt
        exact ok T ((mon (Nat.le_succ t)).trans bt)
      obtain ⟨V,sub,newPaid,rep⟩ := advance (t+1) (U t) old
      let D : ℕ → Finset (Fin m) := fun k => if k ≤ t then U k else V
      have after : D (t+1) = V := if_neg (Nat.not_succ_le_self t)
      refine ⟨D,?_,by rw [after]; exact newPaid,?_⟩
      · intro i j ij
        by_cases hj : j ≤ t
        · have hi := ij.trans hj
          simpa only [D,if_pos hi,if_pos hj] using up ij
        · by_cases hi : i ≤ t
          · simpa only [D,if_pos hi,if_neg hj] using (up hi).trans sub
          · simpa only [D,if_neg hi,if_neg hj] using (show V ⊆ V from Subset.rfl)
      · intro k hk
        by_cases ht : k ≤ t
        · simpa only [D,if_pos ht] using sat k ht
        · have eq : k = t+1 := by omega
          subst k
          rw [after]
          exact rep
  obtain ⟨U,up,_,sat⟩ := build m
  exact ejr_ranking_from_cores A P U up (fun k km => (sat k km km).1)
    (fun k km => (sat k km km).2)

end EJRWallet

open Finset in

theorem ejr_ranking_of_staged_credits {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (P : ℕ → Prop) (B : ℕ → Finset (Fin m)) (mon : Monotone B)
    (q : ℕ → Fin n → ℚ) (pos : ∀ k i, 0 ≤ q k i)
    (inc : ∀ k i, q k i ≤ q (k+1) i)
    (budget : ∀ k, k ≤ m → (∑ i, q (k+1) i) + (B k).card < (k : ℚ) + 1)
    (fund : ∀ k, k ≤ m → P k → ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
      (∀ i ∈ G, (A i ∩ B k).card < r) →
      1 ≤ ∑ i ∈ G,
        let d := r - (A i ∩ B k).card
        if 2 ≤ d then min (q (k+1) i / d) ((q (k+1) i - q k i) / ((d-1 : ℕ) : ℚ))
        else q (k+1) i / d) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m → P k →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  exact EJRWallet.chain A hn P B mon q pos inc budget fund
