import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsAnonymousRule
import AFTD.Kb.GameTheoryEconomics.IsCondorcetConsistent
import AFTD.Kb.GameTheoryEconomics.IsKNomg
import AFTD.Kb.GameTheoryEconomics.Op2119MajorityImmunityBelowHalf
import AFTD.Kb.GameTheoryEconomics.IsCondorcetWinner
import AFTD.Kb.GameTheoryEconomics.SatisfiesMajorityCriterion
import AFTD.Kb.GameTheoryEconomics.VotingOptionSet
import AFTD.Kb.GameTheoryEconomics.OrderTop
import AFTD.Kb.GameTheoryEconomics.HasObviousGroupManipulation
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op_2119_half_electorate_nomg_condorcet_exists

Topic: social_choice   Node: 83c417d05e05

Provenance: formalization of a published result. Source: arXiv:2611.26224 Sec. 8, p. 23

For every even number of voters n ≥ 4 and number of alternatives m ≥ 3 with (n, m) ≠ (4, 3), there exists an anonymous Condorcet-consistent voting rule f : (N → LinearOrder A) → A that is (n/2)-NOMG.
-/

open Set
namespace VoteHalfCodex

variable {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]

noncomputable def rule (d : A) (P : N → LinearOrder A) : A := by
  classical
  exact if h : ∃ x, is_condorcet_winner P x then Classical.choose h else d

theorem cw_unique (P : N → LinearOrder A) (x y : A)
    (hx : is_condorcet_winner P x) (hy : is_condorcet_winner P y) : x = y := by
  classical
  by_contra hxy
  let S : Finset N := Finset.univ.filter (fun i => @LT.lt A (P i).toLT y x)
  let T : Finset N := Finset.univ.filter (fun i => @LT.lt A (P i).toLT x y)
  have hd : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1 : @LT.lt A (P i).toLT y x := (Finset.mem_filter.mp hi).2
    have h2 : @LT.lt A (P i).toLT x y := (Finset.mem_filter.mp hj).2
    exact (@lt_asymm A (P i).toPreorder y x h1) h2
  have hs := hx y (Ne.symm hxy)
  have ht := hy x hxy
  change Fintype.card N < 2*S.card at hs
  change Fintype.card N < 2*T.card at ht
  have hub : (S ∪ T).card ≤ Fintype.card N := by
    simpa using Finset.card_le_card (Finset.subset_univ (S ∪ T))
  rw [Finset.card_union_of_disjoint hd] at hub
  omega

theorem rule_cond (d : A) : is_condorcet_consistent (rule d : (N → LinearOrder A) → A) := by
  classical
  intro P x hx
  unfold rule
  split
  next h =>
    exact cw_unique P _ x (Classical.choose_spec h) hx
  next h => exact False.elim (h ⟨x,hx⟩)

theorem rule_nondefault (d : A) (P : N → LinearOrder A) (x : A)
    (hx : rule d P = x) (hne : x ≠ d) : is_condorcet_winner P x := by
  classical
  unfold rule at hx
  split at hx
  next h => simpa [hx] using (Classical.choose_spec h)
  next h => exact False.elim (hne hx.symm)

theorem cw_perm (P : N → LinearOrder A) (σ : Equiv.Perm N) (x : A) :
    is_condorcet_winner (fun i => P (σ i)) x ↔ is_condorcet_winner P x := by
  classical
  unfold is_condorcet_winner
  apply forall_congr'
  intro y
  apply imp_congr_right
  intro hne
  have heq : (Finset.univ.filter (fun i : N => @LT.lt A (P (σ i)).toLT y x)).card =
      (Finset.univ.filter (fun i : N => @LT.lt A (P i).toLT y x)).card := by
    apply Finset.card_bij (fun i _ => σ i)
    · intro i hi
      simpa using (Finset.mem_filter.mp hi).2
    · intro i hi j hj hij
      exact σ.injective hij
    · intro j hj
      refine ⟨σ.symm j, ?_, by simp⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [σ.apply_symm_apply]
      exact (Finset.mem_filter.mp hj).2
  rw [heq]

theorem rule_anon (d : A) : is_anonymous_rule (rule d : (N → LinearOrder A) → A) := by
  classical
  intro P σ
  by_cases h : ∃ x, is_condorcet_winner P x
  · let x := Classical.choose h
    have hx : is_condorcet_winner P x := Classical.choose_spec h
    have hp : is_condorcet_winner (fun i => P (σ i)) x := (cw_perm P σ x).2 hx
    rw [rule_cond d _ x hp, rule_cond d _ x hx]
  · have hp : ¬ ∃ x, is_condorcet_winner (fun i => P (σ i)) x := by
      rintro ⟨x,hx⟩
      exact h ⟨x,(cw_perm P σ x).1 hx⟩
    simp only [rule, dif_neg h, dif_neg hp]

theorem exists_top (x : A) : ∃ L : LinearOrder A, @order_top A _ _ L = x := by
  classical
  let n := Fintype.card A
  let h : A → ℕ := fun a => if a = x then n else (Fintype.equivFin A a).val
  have hinj : Function.Injective h := by
    intro a b hab
    by_cases ha : a = x
    · by_cases hb : b = x
      · exact ha.trans hb.symm
      · exfalso
        simp only [h, ha, hb, if_true, if_false] at hab
        have := (Fintype.equivFin A b).isLt
        omega
    · by_cases hb : b = x
      · exfalso
        simp only [h, ha, hb, if_true, if_false] at hab
        have := (Fintype.equivFin A a).isLt
        omega
      · simp only [h, ha, hb, if_false] at hab
        exact (Fintype.equivFin A).injective (Fin.ext hab)
  refine ⟨LinearOrder.lift' h hinj, ?_⟩
  rw [order_top]
  rw [@Finset.max'_eq_iff A (LinearOrder.lift' h hinj) Finset.univ Finset.univ_nonempty x]
  refine ⟨Finset.mem_univ x, ?_⟩
  intro b _
  change h b ≤ h x
  simp only [h, if_true]
  by_cases hb : b = x
  · simp [hb]
  · simp only [hb, if_false]
    have := (Fintype.equivFin A b).isLt
    omega

theorem lt_top (L : LinearOrder A) (y : A) (h : y ≠ @order_top A _ _ L) :
    @LT.lt A L.toLT y (@order_top A _ _ L) := by
  letI : LinearOrder A := L
  have hle : y ≤ @order_top A _ _ L := by
    exact Finset.le_max' Finset.univ y (Finset.mem_univ y)
  exact lt_of_le_of_ne hle h

theorem rule_majority (d : A) : satisfies_majority_criterion (rule d : (N → LinearOrder A) → A) := by
  classical
  intro P x hx
  apply rule_cond d P x
  intro y hy
  have hsub : Finset.univ.filter (fun i => @order_top A _ _ (P i) = x) ⊆
      Finset.univ.filter (fun i => @LT.lt A (P i).toLT y x) := by
    intro i hi
    have heq := (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ i, ?_⟩
    have hneq : y ≠ @order_top A _ _ (P i) := by simpa [heq] using hy
    simpa [heq] using lt_top (P i) y hneq
  have := Finset.card_le_card hsub
  omega

theorem default_option (d : A) (C : Finset N) (P : N → LinearOrder A)
    (hC : 2*C.card ≤ Fintype.card N) : d ∈ voting_option_set (rule d) C P := by
  classical
  obtain ⟨Ld, hLd⟩ := exists_top d
  let Q : N → LinearOrder A := fun i => if i ∈ C then P i else Ld
  refine ⟨Q, ?_, ?_⟩
  · intro i hi
    simp [Q,hi]
  · by_contra hne
    have hw := rule_nondefault d Q (rule d Q) rfl hne
    letI : DecidablePred (fun i : N => @LT.lt A (Q i).toLT d (rule d Q)) :=
      fun i => @LinearOrder.toDecidableLT A (Q i) d (rule d Q)
    have hs : (Finset.univ.filter (fun i => @LT.lt A (Q i).toLT d (rule d Q))) ⊆ C := by
      intro i hi
      by_contra hnot
      have hrank := (Finset.mem_filter.mp hi).2
      have hy : rule d Q ≠ @order_top A _ _ Ld := by simpa [hLd] using hne
      have htop : @LT.lt A Ld.toLT (rule d Q) d := by simpa [hLd] using lt_top Ld (rule d Q) hy
      have hqi : Q i = Ld := by simp [Q,hnot]
      rw [hqi] at hrank
      have hrank' : @LT.lt A Ld.toLT d (rule d Q) := hrank
      exact (@lt_asymm A Ld.toPreorder _ _ htop) hrank'
    have hcard := Finset.card_le_card hs
    have hwin := hw d (Ne.symm hne)
    change Fintype.card N < 2 * (Finset.univ.filter (fun i => @LT.lt A (Q i).toLT d (rule d Q))).card at hwin
    omega

theorem top_option (d : A) (C : Finset N) (P : N → LinearOrder A)
    (hC : 2*C.card ≤ Fintype.card N) (i : N) (hi : i ∈ C) :
    @order_top A _ _ (P i) ∈ voting_option_set (rule d) C P := by
  classical
  let x : A := @order_top A _ _ (P i)
  obtain ⟨Lx,hLx⟩ := exists_top x
  let Q : N → LinearOrder A := fun j => if j ∈ C then P j else Lx
  refine ⟨Q, ?_, ?_⟩
  · intro j hj
    simp [Q,hj]
  · apply rule_cond d Q x
    intro y hy
    letI : DecidablePred (fun j : N => @LT.lt A (Q j).toLT y x) :=
      fun j => @LinearOrder.toDecidableLT A (Q j) y x
    have hsub : insert i (Finset.univ \ C) ⊆
        Finset.univ.filter (fun j => @LT.lt A (Q j).toLT y x) := by
      intro j hj
      have hj' : j = i ∨ j ∈ Finset.univ \ C := Finset.mem_insert.mp hj
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hj' with heq | hj'
      · subst j
        have hy' : y ≠ @order_top A _ _ (P i) := by simpa [x] using hy
        have hqi : Q i = P i := by simp [Q,hi]
        rw [hqi]
        simpa [x] using lt_top (P i) y hy'
      · have hjC : j ∉ C := (Finset.mem_sdiff.mp hj').2
        have hy' : y ≠ @order_top A _ _ Lx := by simpa [hLx] using hy
        have hqj : Q j = Lx := by simp [Q,hjC]
        rw [hqj]
        simpa [hLx] using lt_top Lx y hy'
    have hcard := Finset.card_le_card hsub
    have hin : i ∉ Finset.univ \ C := by simp [hi]
    rw [Finset.card_insert_of_notMem hin, Finset.card_univ_sdiff] at hcard
    have hle : C.card ≤ Fintype.card N := by simpa using Finset.card_le_card (Finset.subset_univ C)
    change Fintype.card N < 2 * (Finset.univ.filter (fun j => @LT.lt A (Q j).toLT y x)).card
    omega

theorem rule_nomg (d : A) : is_k_nomg (rule d : (N → LinearOrder A) → A) (Fintype.card N / 2) := by
  classical
  intro C hCne hC
  have hC2 : 2*C.card ≤ Fintype.card N := by omega
  by_cases hsmall : 2*C.card < Fintype.card N
  · exact (op_2119_majority_immunity_below_half (rule d) (rule_majority d) C.card hsmall) C hCne le_rfl
  · have hhalf : Fintype.card N = 2*C.card := by omega
    rintro ⟨P, Pdev, hman⟩
    obtain ⟨i0,hi0⟩ := hCne
    unfold has_obvious_group_manipulation at hman
    rcases hman with ⟨x,hx,hbetter⟩ | ⟨y,hy,hbetter⟩
    · have hdefault := default_option d C Pdev hC2
      have hxi : @LT.lt A (P i0).toLT x d := hbetter d hdefault i0 hi0
      have hxne : x ≠ d := by
        intro he
        subst x
        exact (@lt_irrefl A (P i0).toPreorder d) hxi
      obtain ⟨Q,hagree,hQ⟩ := hx
      have hw := rule_nondefault d Q x hQ hxne
      have hwin := hw d (Ne.symm hxne)
      letI : DecidablePred (fun i : N => @LT.lt A (Q i).toLT d x) :=
        fun i => @LinearOrder.toDecidableLT A (Q i) d x
      have hsub : Finset.univ.filter (fun i => @LT.lt A (Q i).toLT d x) ⊆
          Finset.univ \ C := by
        intro i hi
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        intro hiC
        have h1 : @LT.lt A (Q i).toLT d x := (Finset.mem_filter.mp hi).2
        have h2 : @LT.lt A (P i).toLT x d := hbetter d hdefault i hiC
        rw [← hagree i hiC] at h2
        exact (@lt_asymm A (Q i).toPreorder d x h1) h2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_univ_sdiff] at hcard
      have hle : C.card ≤ Fintype.card N := by simpa using Finset.card_le_card (Finset.subset_univ C)
      omega
    · have htop := top_option d C P hC2 i0 hi0
      have hlt := hbetter (@order_top A _ _ (P i0)) htop i0 hi0
      letI : LinearOrder A := P i0
      have hle : y ≤ @order_top A _ _ (P i0) := Finset.le_max' Finset.univ y (Finset.mem_univ y)
      exact (not_lt_of_ge hle) hlt

theorem main (d : A) : is_anonymous_rule (rule d : (N → LinearOrder A) → A) ∧
    is_condorcet_consistent (rule d : (N → LinearOrder A) → A) ∧ is_k_nomg (rule d : (N → LinearOrder A) → A) (Fintype.card N / 2) :=
  ⟨rule_anon d, rule_cond d, rule_nomg d⟩

end VoteHalfCodex

/-- Open problem OP-2119: Existence of anonymous Condorcet-consistent (n/2)-NOMG voting rules for even electorates. -/
theorem op_2119_half_electorate_nomg_condorcet_exists
    {N A : Type*} [Fintype N] [Fintype A] [Nonempty A]
    (hn : Even (Fintype.card N)) (hn4 : 4 ≤ Fintype.card N)
    (hm : 3 ≤ Fintype.card A) (h_ex : (Fintype.card N, Fintype.card A) ≠ (4, 3)) :
    ∃ f : (N → LinearOrder A) → A,
      is_anonymous_rule f ∧ is_condorcet_consistent f ∧ is_k_nomg f (Fintype.card N / 2) := by
  classical
  let d : A := Classical.choice (inferInstance : Nonempty A)
  exact ⟨VoteHalfCodex.rule d, VoteHalfCodex.main d⟩
