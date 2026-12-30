import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrSingletonCompletion
import AFTD.Kb.GameTheoryEconomics.EjrRateRebate
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_two_rates

Topic: social_choice   Node: 6b0226121f45

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Q2. All-prefix EJR rankings via nested individual supplements and disjoint common approvals. Compare arXiv:2302.01989 Proposition 8 and arXiv:2612.35194 pp. 2–3.

Let monotone base committees at size k provide at least min(d_i,floor(kq/n)) approvals to i. Suppose q times the base size plus the sum of positive faster entitlements above d_i fits kq. If each unsatisfied claim above floor(k/n) has at least q voters and level at most floor(kq/n), a ranking satisfies EJR at every prefix.
-/

open Finset

theorem ejr_ranking_two_rates {n m q : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (hq : 0 < q) (B : ℕ → Finset (Fin m)) (d : Fin n → ℕ)
    (mon : Monotone B)
    (base : ∀ k, k ≤ m → ∀ i, min (d i) (k*q/n) ≤ (A i ∩ B k).card)
    (budget : ∀ k, k ≤ m → (B k).card*q + ∑ i, (k*q/n - d i) ≤ k*q)
    (low : ∀ k, k ≤ m → ∀ l, k/n < l → ∀ G : Finset (Fin n),
      is_ejr_cohesive_group A k l G →
        (∃ i ∈ G, l ≤ (A i ∩ B k).card) ∨ (q ≤ G.card ∧ l ≤ k*q/n)) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  classical
  let credit (k : ℕ) (W : Finset (Fin m)) (i : Fin n) :=
    min (k*q/n) (A i ∩ (B k ∪ W)).card - d i
  let paid (k : ℕ) (W : Finset (Fin m)) := W.card*q ≤ ∑ i, credit k W i
  let sat (k : ℕ) (W : Finset (Fin m)) :=
    ∀ l, k/n < l → ∀ G : Finset (Fin n), is_ejr_cohesive_group A k l G →
      ∃ i ∈ G, l ≤ (A i ∩ (B k ∪ W)).card
  have grow (k : ℕ) (hk : k ≤ m) (V : Finset (Fin m)) (hv : paid k V) :
      ∃ W, V ⊆ W ∧ paid k W ∧ sat k W := by
    let T := univ.filter fun W : Finset (Fin m) => V ⊆ W ∧ paid k W
    have ne : T.Nonempty := ⟨V, mem_filter.mpr ⟨mem_univ _, Subset.rfl, hv⟩⟩
    obtain ⟨W,hw,top⟩ := T.exists_max_image Finset.card ne
    obtain ⟨vw,pw⟩ := (mem_filter.mp hw).2
    refine ⟨W,vw,pw,?_⟩
    intro l hl G cg
    by_contra bad
    have miss (i : Fin n) (hi : i ∈ G) : (A i ∩ (B k ∪ W)).card < l :=
      lt_of_not_ge fun h => bad ⟨i,hi,h⟩
    rcases low k hk l hl G cg with ⟨i,hi,h⟩ | ⟨size,cap⟩
    · exact bad ⟨i,hi,h.trans (card_le_card (inter_subset_inter_left subset_union_left))⟩
    let C := univ.filter fun c => ∀ i ∈ G, c ∈ A i
    have plenty : l ≤ C.card := cg.2
    have missing : ¬ C ⊆ B k ∪ W := by
      intro sub
      obtain ⟨i,hi⟩ := card_pos.mp (hq.trans_le size)
      exact (miss i hi).not_ge (plenty.trans (card_le_card fun c hc =>
        mem_inter.mpr ⟨(mem_filter.mp hc).2 i hi, sub hc⟩))
    obtain ⟨c,hc,fresh⟩ := not_subset.mp missing
    have outside : c ∉ W := fun h => fresh (mem_union_right _ h)
    have gain (i : Fin n) :
        credit k W i + (if i ∈ G then 1 else 0) ≤ credit k (insert c W) i := by
      have inc : (A i ∩ (B k ∪ W)).card ≤ (A i ∩ (B k ∪ insert c W)).card :=
        card_le_card (inter_subset_inter_left (union_subset_union (Subset.refl _) (subset_insert _ _)))
      by_cases hi : i ∈ G
      · have lo := (base k hk i).trans (card_le_card
          (inter_subset_inter_left (show B k ⊆ B k ∪ W from subset_union_left)))
        have lt := miss i hi
        have plus : (A i ∩ (B k ∪ insert c W)).card = (A i ∩ (B k ∪ W)).card + 1 := by
          rw [union_insert, inter_insert_of_mem ((mem_filter.mp hc).2 i hi),
            card_insert_of_notMem (fun h => fresh (mem_inter.mp h).2)]
        unfold credit
        rw [if_pos hi, plus]
        omega
      · unfold credit
        rw [if_neg hi, add_zero]
        exact Nat.sub_le_sub_right (min_le_min le_rfl inc) _
    have sumgain : (∑ i, credit k W i) + G.card ≤ ∑ i, credit k (insert c W) i := by
      have h := sum_le_sum (s := univ) (fun i _ => gain i)
      simpa only [sum_add_distrib, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id] using h
    have newpaid : paid k (insert c W) := by
      unfold paid
      rw [card_insert_of_notMem outside, add_mul, one_mul]
      exact (Nat.add_le_add pw size).trans sumgain
    have h := top (insert c W) (mem_filter.mpr ⟨mem_univ _,vw.trans (subset_insert _ _),newpaid⟩)
    rw [card_insert_of_notMem outside] at h
    omega
  have chain (a : ℕ) (ha : a ≤ m) :
      ∃ U : ℕ → Finset (Fin m), Monotone U ∧ ∀ k, k ≤ a → paid k (U k) ∧ sat k (U k) := by
    induction a with
    | zero =>
      obtain ⟨W,_,hw,sw⟩ := grow 0 ha ∅ (by simp [paid])
      refine ⟨fun _ => W,fun _ _ _ => le_rfl,?_⟩
      intro k hk
      obtain rfl : k = 0 := by omega
      exact ⟨hw,sw⟩
    | succ a ih =>
      obtain ⟨U,mu,ok⟩ := ih (by omega)
      have pay : paid (a+1) (U a) := by
        apply (show (U a).card*q ≤ ∑ i, credit a (U a) i from (ok a le_rfl).1).trans
        refine sum_le_sum fun i _ => Nat.sub_le_sub_right (min_le_min ?_ ?_) _
        · exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))
        · exact card_le_card (inter_subset_inter_left
            (union_subset_union (mon (Nat.le_succ a)) (Subset.refl _)))
      obtain ⟨W,sub,hw,sw⟩ := grow (a+1) ha (U a) pay
      refine ⟨fun k => if k ≤ a then U k else W,?_,?_⟩
      · intro i j ij
        by_cases hj : j ≤ a
        · simpa only [if_pos hj,if_pos (ij.trans hj)] using mu ij
        · simp only [if_neg hj]
          split
          · exact (mu (show i ≤ a by assumption)).trans sub
          · exact le_rfl
      · intro k hk
        by_cases h : k ≤ a
        · simp only [if_pos h]
          exact ok k h
        · obtain rfl : k = a+1 := by omega
          simp only [if_neg h]
          exact ⟨hw,sw⟩
  obtain ⟨U,mu,ok⟩ := chain m le_rfl
  refine ejr_singleton_completion A hn (fun k => B k ∪ U k)
    (fun _ _ h => union_subset_union (mon h) (mu h)) ?_ (fun k hk => (ok k hk).2)
  intro k hk
  let debt := fun i => k/n - (A i ∩ (B k ∪ U k)).card
  have bound : (U k).card*q + (∑ i, debt i)*q ≤ ∑ i, (k*q/n - d i) := by
    have current : (U k).card*q ≤ ∑ i, credit k (U k) i := (ok k hk).1
    refine (Nat.add_le_add_right current _).trans ?_
    rw [sum_mul,← sum_add_distrib]
    exact sum_le_sum fun i _ => ejr_rate_rebate hn hq ((base k hk i).trans
      (card_le_card (inter_subset_inter_left subset_union_left)))
  apply Nat.le_of_mul_le_mul_right _ hq
  change ((B k ∪ U k).card + ∑ i, debt i)*q ≤ k*q
  rw [add_mul]
  refine (Nat.add_le_add_right (Nat.mul_le_mul_right q (card_union_le _ _)) _).trans ?_
  rw [add_mul,add_assoc]
  exact (Nat.add_le_add le_rfl bound).trans (budget k hk)
