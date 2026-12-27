import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsMatroidRankValuation
import AFTD.Kb.GameTheoryEconomics.HasBinaryMarginals
import AFTD.Kb.GameTheoryEconomics.IsSubmodular
import AFTD.Kb.GameTheoryEconomics.SubmodUnionMarginalLe

/-!
# matroid_rank_saturated_partition

Topic: fair_division   Node: 9ef5863e863d

Provenance: helper lemma. Partition lemma for OP-4563, IN-2947. Finite matroid union with an explicit saturated part for the transformed rank problem.

For any positive number n of agent-specific matroid ranks on a common finite set of goods, some subset D can be partitioned among the agents so that each gets its full rank of D. The complement can be partitioned so that for each agent the rank of D together with its own complementary piece equals its rank of D plus the cardinality of the piece.
-/

set_option maxHeartbeats 1800000
namespace RankMarket
open Finset
variable {n m : ℕ} {r : Finset (Fin m) → ℝ}

lemma rank_mono (h : is_matroid_rank_valuation r) : Monotone r := by
  have up (T S : Finset (Fin m)) : r S ≤ r (S ∪ T) := by
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [union_insert]
      by_cases e : a ∈ S ∪ T
      · rwa [insert_eq_of_mem e]
      rcases h.2.2 _ _ e with d | d <;> rw [d] <;> linarith
  intro S T st
  simpa only [union_eq_right.mpr st] using up T S

lemma rank_nat (h : is_matroid_rank_valuation r) (S : Finset (Fin m)) :
    ∃ k : ℕ, r S = k := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp [h.1]⟩
  | insert a S ha ih =>
    obtain ⟨k,hk⟩ := ih
    rcases h.2.2 _ _ ha with d | d
    · exact ⟨k,d.trans hk⟩
    · exact ⟨k+1,by rw [d,hk,Nat.cast_add,Nat.cast_one]⟩

lemma rank_card (h : is_matroid_rank_valuation r) (S : Finset (Fin m)) :
    r S ≤ (S.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [h.1]
  | insert a S ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
    rcases h.2.2 _ _ ha with d | d <;> linarith

lemma rank_contract (h : is_matroid_rank_valuation r) (D : Finset (Fin m)) :
    is_matroid_rank_valuation (fun X => r (D ∪ X) - r D) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro S T a st at'
    simp only [union_insert]
    by_cases ha : a ∈ D ∪ T
    · rw [insert_eq_of_mem ha]
      linarith only [rank_mono h (subset_insert a (D ∪ S))]
    linarith only [h.2.1 (D ∪ S) (D ∪ T) a (union_subset_union (Subset.refl D) st) ha]
  · intro S a _
    simp only [union_insert]
    by_cases ha : a ∈ D ∪ S
    · left; rw [insert_eq_of_mem ha]
    rcases h.2.2 _ _ ha with d | d
    · left; rw [d]
    · right; linarith only [d]

lemma rank_sum_nat (v : Fin n → Finset (Fin m) → ℝ)
    (hv : ∀ i, is_matroid_rank_valuation (v i)) (S : Finset (Fin m)) :
    ∃ k : ℕ, (∑ i, v i S) = (k : ℝ) := by
  choose a ha using fun i => rank_nat (hv i) S
  exact ⟨∑ i, a i,by simp only [ha,Nat.cast_sum]⟩

lemma rank_inside {B : Fin n → Finset (Fin m)} {G : Finset (Fin m)}
    (u : univ.biUnion B = G) (i : Fin n) : B i ⊆ G := by
  rw [← u]
  exact fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩

lemma rank_same {a b : Fin n → ℝ} (le : ∀ i, a i ≤ b i)
    (ge : ∑ i, b i ≤ ∑ i, a i) (i : Fin n) : a i = b i := by
  by_contra bad
  exact (sum_lt_sum (s := univ) (fun j _ => le j)
    ⟨i,mem_univ _,lt_of_le_of_ne (le i) bad⟩).not_ge ge

/-- The allowance b bounds the number of goods in excess of total assigned rank.
A tight proper subset can be assigned first, contracting only the goods each
agent receives. In its absence one can place a single good using the slack. -/
lemma rank_pack (hn : 0 < n) (G : Finset (Fin m)) :
    ∀ (v : Fin n → Finset (Fin m) → ℝ), (∀ i, is_matroid_rank_valuation (v i)) →
    ∀ b : ℕ, (∀ S ⊆ G, (S.card : ℝ) ≤ (∑ i, v i S) + b) →
    ∃ B : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      univ.biUnion B = G ∧ (G.card : ℝ) ≤ (∑ i, v i (B i)) + b := by
  classical
  induction G using Finset.strongInductionOn with
  | _ G ih =>
    intro v hv b hall
    rcases G.eq_empty_or_nonempty with he | ne
    · subst G
      refine ⟨fun _ => ∅,by simp,by ext x; simp,?_⟩
      simpa using hall ∅ (Subset.refl ∅)
    have put (T : Finset (Fin m)) (sub : T ⊆ G) (nt : T.Nonempty)
        (P : Fin n → Finset (Fin m)) (pd : ∀ i j, i ≠ j → Disjoint (P i) (P j))
        (pu : univ.biUnion P = T) (c : ℕ)
        (pay : (T.card : ℝ) + c ≤ (∑ i, v i (P i)) + b)
        (rest : ∀ S ⊆ G \ T, (S.card : ℝ) ≤ (∑ i, (v i (P i ∪ S) - v i (P i))) + c) :
        ∃ B : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
          univ.biUnion B = G ∧ (G.card : ℝ) ≤ (∑ i, v i (B i)) + b := by
      obtain ⟨Q,qd,qu,qr⟩ := ih (G \ T) (sdiff_ssubset sub nt)
        (fun i S => v i (P i ∪ S) - v i (P i))
        (fun i => rank_contract (hv i) (P i)) c rest
      have pq (i j) : Disjoint (P i) (Q j) :=
        (disjoint_sdiff.mono_left (rank_inside pu i)).mono_right (rank_inside qu j)
      refine ⟨fun i => P i ∪ Q i, ?_, ?_, ?_⟩
      · intro i j ij
        exact disjoint_union_left.mpr
          ⟨disjoint_union_right.mpr ⟨pd i j ij,pq i j⟩,
            disjoint_union_right.mpr ⟨(pq j i).symm,qd i j ij⟩⟩
      · calc
          _ = (univ.biUnion P) ∪ (univ.biUnion Q) := by
            ext x
            simp only [mem_biUnion,mem_univ,true_and,mem_union]
            exact exists_or
          _ = G := by rw [pu,qu,union_sdiff_of_subset sub]
      · have count : (T.card : ℝ) + ((G \ T).card : ℝ) = G.card := by
          exact_mod_cast (card_union_of_disjoint
            (show Disjoint T (G \ T) from disjoint_sdiff)).symm.trans
              (congrArg card (union_sdiff_of_subset sub))
        rw [sum_sub_distrib] at qr
        linarith only [count,pay,qr]
    by_cases tight : ∃ T : Finset (Fin m), T ⊂ G ∧ T.Nonempty ∧
        (T.card : ℝ) = (∑ i, v i T) + b
    · obtain ⟨T,tg,nt,eq⟩ := tight
      obtain ⟨P,pd,pu,pr⟩ := ih T tg v hv b (fun _ st => hall _ (st.trans tg.1))
      refine put T tg.1 nt P pd pu 0 (by simpa using pr) ?_
      intro S ss
      have h := hall (T ∪ S) (union_subset tg.1 (ss.trans sdiff_subset))
      rw [card_union_of_disjoint (disjoint_sdiff.mono_right ss),Nat.cast_add] at h
      have d : (∑ i, (v i (T ∪ S) - v i T)) ≤
          ∑ i, (v i (P i ∪ S) - v i (P i)) :=
        sum_le_sum fun i _ => submod_union_marginal_le (v i) (rank_mono (hv i))
          (hv i).2.1 (rank_inside pu i) S
      rw [sum_sub_distrib] at d
      linarith only [h,eq,d]
    obtain ⟨e,eg⟩ := ne
    have es : ({e} : Finset (Fin m)) ⊆ G := singleton_subset_iff.mpr eg
    have single (j) : v j {e} = 0 ∨ v j {e} = 1 := by
      simpa [(hv j).1] using (hv j).2.2 ∅ e (by simp)
    have pick : ∃ (a : Fin n) (c : ℕ), 1 + (c : ℝ) = v a {e} + b := by
      by_cases good : ∃ i, v i {e} = 1
      · obtain ⟨i,hi⟩ := good
        exact ⟨i,b,by rw [hi]⟩
      have z (i) := (single i).resolve_right (fun h => good ⟨i,h⟩)
      have pos := hall {e} es
      simp only [card_singleton,Nat.cast_one,z,sum_const_zero,zero_add] at pos
      cases b with
      | zero => norm_num at pos
      | succ d => exact ⟨⟨0,hn⟩,d,by rw [z,Nat.cast_succ]; ring⟩
    obtain ⟨a,c,ac⟩ := pick
    let P : Fin n → Finset (Fin m) := fun i => if i = a then {e} else ∅
    have pd (i j) (ij : i ≠ j) : Disjoint (P i) (P j) := by
      by_cases ha : i = a
      · subst i; simp [P,Ne.symm ij]
      simp [P,ha]
    have pu : univ.biUnion P = {e} := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
        by_cases ia : i = a
        · simpa only [P,if_pos ia] using hi
        simp [P,ia] at hi
      · intro hx
        exact mem_biUnion.mpr ⟨a,mem_univ _,by simpa only [P,if_pos rfl] using hx⟩
    have score : (∑ i, v i (P i)) = v a {e} := by
      rw [sum_eq_single a]
      · simp [P]
      · intro j _ ja
        simp [P,ja,(hv j).1]
      · simp
    refine put {e} es (singleton_nonempty e) P pd pu c
      (by rw [score,card_singleton,Nat.cast_one]; exact ac.le) ?_
    intro S ss
    rcases S.eq_empty_or_nonempty with z|ns
    · subst S; simp
    have sg : S ⊂ G := ⟨ss.trans sdiff_subset, fun bad =>
      (mem_sdiff.mp (ss (bad eg))).2 (mem_singleton_self _)⟩
    have lt : (S.card : ℝ) < (∑ i, v i S) + b :=
      lt_of_le_of_ne (hall S sg.1) (fun h => tight ⟨S,sg,ns,h⟩)
    have slack : (S.card : ℝ) + 1 ≤ (∑ i, v i S) + b := by
      obtain ⟨k,hk⟩ := rank_sum_nat v hv S
      rw [hk] at lt ⊢
      have l : S.card < k+b := by exact_mod_cast lt
      exact_mod_cast Nat.succ_le_of_lt l
    have grow : (∑ i, v i S) ≤ ∑ i, v i (P i ∪ S) :=
      sum_le_sum fun i _ => rank_mono (hv i) subset_union_right
    rw [sum_sub_distrib,score]
    linarith only [slack,grow,ac]

lemma rank_parts (hn : 0 < n) (G : Finset (Fin m)) (r : Fin n → Finset (Fin m) → ℝ)
    (hr : ∀ i, is_matroid_rank_valuation (r i))
    (hall : ∀ S ⊆ G, (S.card : ℝ) ≤ ∑ i, r i S) :
    ∃ B : Fin n → Finset (Fin m), (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      univ.biUnion B = G ∧ ∀ i, r i (B i) = ((B i).card : ℝ) := by
  obtain ⟨B,d,u,rk⟩ := rank_pack hn G r hr 0 (fun S h => by simpa using hall S h)
  have count : G.card = ∑ i, (B i).card :=
    (congrArg card u).symm.trans (card_biUnion (fun i _ j _ ij => d i j ij))
  rw [count,Nat.cast_sum,Nat.cast_zero,add_zero] at rk
  exact ⟨B,d,u,rank_same (fun i => rank_card (hr i) (B i)) rk⟩

end RankMarket

open Finset RankMarket

theorem matroid_rank_saturated_partition {n m : ℕ} (hn : 0 < n) (r : Fin n → Finset (Fin m) → ℝ)
    (hr : ∀ i, is_matroid_rank_valuation (r i)) :
    ∃ (D : Finset (Fin m)) (B C : Fin n → Finset (Fin m)),
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (univ.biUnion B = D) ∧ (∀ i, r i (B i) = r i D) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (univ.biUnion C = Dᶜ) ∧ (∀ i, r i (D ∪ C i) = r i D + ((C i).card : ℝ)) := by
  classical
  let gap (S : Finset (Fin m)) := (S.card : ℝ) - ∑ i, r i S
  obtain ⟨D,_,best⟩ := exists_max_image univ gap ⟨∅,mem_univ _⟩
  have bound (S : Finset (Fin m)) : (S.card : ℝ) - ∑ i, r i S ≤
      (D.card : ℝ) - ∑ i, r i D := best S (mem_univ _)
  have integer : ∃ b : ℕ, (D.card : ℝ) = (∑ i, r i D) + b := by
    have h := bound ∅
    have z : ∀ i, r i ∅ = 0 := fun i => (hr i).1
    simp only [card_empty,Nat.cast_zero,z,sum_const_zero,sub_zero] at h
    obtain ⟨k,hk⟩ := rank_sum_nat r hr D
    rw [hk] at h ⊢
    have le : k ≤ D.card := by exact_mod_cast (sub_nonneg.mp h)
    exact ⟨D.card-k,by rw [Nat.cast_sub le]; ring⟩
  obtain ⟨b,eq⟩ := integer
  obtain ⟨B,bd,bu,br⟩ := rank_pack hn D r hr b (fun S _ => by linarith only [bound S,eq])
  have sat : ∀ i, r i (B i) = r i D := rank_same
    (a := fun i => r i (B i)) (b := fun i => r i D)
    (fun i => rank_mono (hr i) (rank_inside bu i)) (by linarith only [br,eq])
  have rem (S : Finset (Fin m)) (ss : S ⊆ Dᶜ) :
      (S.card : ℝ) ≤ ∑ i, (r i (D ∪ S) - r i D) := by
    have h := bound (D ∪ S)
    have d : Disjoint D S := disjoint_left.mpr (fun _ x y => mem_compl.mp (ss y) x)
    rw [card_union_of_disjoint d,Nat.cast_add] at h
    rw [sum_sub_distrib]
    linarith only [h]
  obtain ⟨C,cd,cu,cr⟩ := rank_parts hn Dᶜ (fun i S => r i (D ∪ S) - r i D)
    (fun i => rank_contract (hr i) D) rem
  refine ⟨D,B,C,bd,bu,sat,cd,cu,?_⟩
  intro i
  linarith only [cr i]
