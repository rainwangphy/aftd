import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrHighReserveCompletion
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_finish_reserved_pair

Topic: social_choice   Node: 3d36125753ec

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. Extract the last reserve step of ejr_two_hit_full_core independently of its cover hypotheses. The per-voter remaining credit divided by the shortfall is at least b/r for an unmet r. Apply ejr_high_reserve_completion and the nested padding of ejr_overlapping_cover_pair.

At sizes a≤b≤m on a profile of n positive voters, take sets E contained in W, with E meeting every early EJR requirement and W meeting all late ones at levels r with ra>b. Assume n times the size of E fits na, and n times the size of W plus the sum of max(0,b−av) over voters with v approvals in W fits nb. Then some size-a EJR committee is contained in a size-b EJR committee.
-/

open Finset
set_option maxHeartbeats 1200000

theorem ejr_finish_reserved_pair {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ab : a ≤ b) (bm : b ≤ m) (E W : Finset (Fin m)) (ew : E ⊆ W)
    (early : E.card*n ≤ (univ : Finset (Fin n)).card*a)
    (late : W.card*n + (∑ i : Fin n, (b - (A i ∩ W).card*a)) ≤
      (univ : Finset (Fin n)).card*b)
    (one : ∀ r, 1 ≤ r → ∀ G ⊆ (univ : Finset (Fin n)), is_ejr_cohesive_group A a r G →
      ∃ i ∈ G, r ≤ (A i ∩ E).card)
    (hi : ∀ r, b < r*a → ∀ G ⊆ (univ : Finset (Fin n)), is_ejr_cohesive_group A b r G →
      ∃ i ∈ G, r ≤ (A i ∩ W).card) :
    ∃ U V : Finset (Fin m), U ⊆ V ∧ is_ejr_committee A a U ∧ is_ejr_committee A b V := by
  classical
  let S : Finset (Fin n) := univ
  let q (i : Fin n) : ℚ := ((b - (A i ∩ W).card*a : ℕ) : ℚ)
  have cost : W.card*(n:ℚ) + ∑ i ∈ S, q i ≤ S.card*(b:ℚ) := by
    unfold q S
    exact_mod_cast late
  have ready (i : Fin n) (_ : i ∈ S) :
      ((if b < ((A i ∩ W).card+1)*(b+1) then 0
        else b-(A i ∩ W).card*(b+1) : ℕ) : ℚ) ≤ q i := by
    have h := Nat.mul_le_mul_right (b+1) (show 1 ≤ (A i ∩ W).card+1 by omega)
    rw [one_mul] at h
    rw [if_pos (by omega), Nat.cast_zero]
    unfold q
    positivity
  have price (r : ℕ) (high : b < r*(b+1)) (G) (gs : G ⊆ S)
      (cg : is_ejr_cohesive_group A b r G) (miss : ∀ i ∈ G, (A i ∩ W).card < r) :
      (n:ℚ) ≤ ∑ i ∈ G, q i / ((r-(A i ∩ W).card : ℕ) : ℚ) := by
    have rp : 0 < r := Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) high)
    have low : r*a ≤ b := by
      by_contra! large
      obtain ⟨i,ig,ok⟩ := hi r large G gs cg
      exact (miss i ig).not_ge ok
    have z : (0:ℚ) < r := by exact_mod_cast rp
    refine le_trans (b := ∑ _i ∈ G, (b:ℚ)/r) ?_ (sum_le_sum fun i ig => ?_)
    · rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      apply (le_div_iff₀ z).mpr
      exact_mod_cast (show n*r ≤ G.card*b by rw [mul_comm n]; exact cg.1)
    · have lt : (A i ∩ W).card < r := miss i ig
      have pos : (0:ℚ) < ((r-(A i ∩ W).card : ℕ) : ℚ) := by exact_mod_cast Nat.sub_pos_of_lt (miss i ig)
      apply (div_le_div_iff₀ z pos).mpr
      unfold q
      exact_mod_cast (show b * (r - (A i ∩ W).card) ≤ (b-(A i ∩ W).card*a)*r by
        rw [Nat.mul_sub,Nat.sub_mul,mul_assoc ((A i ∩ W).card),mul_comm a r,mul_comm b ((A i ∩ W).card)]
        have := Nat.mul_le_mul_left ((A i ∩ W).card) low
        omega)
  obtain ⟨F,wf,vc,all⟩ := ejr_high_reserve_completion A hn S W q (a := b+1) ready cost price
  have finalCost : F.card*n ≤ (univ : Finset (Fin n)).card*b :=
    (Nat.le_add_right _ _).trans vc
  have ef := ew.trans wf
  simp only [card_univ,Fintype.card_fin] at early finalCost
  rw [mul_comm n a] at early
  rw [mul_comm n b] at finalCost
  obtain ⟨V,fv,_,vc⟩ := exists_subsuperset_card_eq (subset_univ F)
    (Nat.le_of_mul_le_mul_right finalCost hn) (by simpa using bm)
  obtain ⟨U,eu,uv,uc⟩ := exists_subsuperset_card_eq (ef.trans fv)
    (Nat.le_of_mul_le_mul_right early hn) (by omega)
  refine ⟨U,V,uv,⟨uc,?_⟩,⟨vc,?_⟩⟩
  · intro r hr G cg
    obtain ⟨i,h,ok⟩ := one r hr G (subset_univ G) cg
    exact ⟨i,h,ok.trans (card_le_card (inter_subset_inter_left eu))⟩
  · intro r hr G cg
    have z := Nat.mul_le_mul_right (b+1) hr
    rw [one_mul] at z
    obtain ⟨i,h,ok⟩ := all r (by omega) G (subset_univ G) cg
    exact ⟨i,h,ok.trans (card_le_card (inter_subset_inter_left fv))⟩
