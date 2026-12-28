import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.EjrNoUniformZeroReserve

/-!
# not_ejr_mixed_high_bases

Topic: social_choice   Node: 1e96a8f0df0d

Provenance: original. Related work: refutes `ejr_mixed_high_bases`

The statement `ejr_mixed_high_bases` is false: In the size-ratio interval (4,5), experiment 84887 and ejr_no_uniform_zero_reserve with c=1 give a counterexample on a voter subset with one two-seat row and a complete product of five-seat groups. The proposed early and late bounds fail even if the sets need not be nested. OP-22 remains open.
-/

open Finset

theorem not_ejr_mixed_high_bases : ¬ (∀ {n m a b : ℕ} (A : Fin n → Finset (Fin m))
    (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ m)
    (S : Finset (Fin n))
    (small : ∀ r, 1 ≤ r → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → r*a < 2*b), ∃ U V : Finset (Fin m), U ⊆ V ∧
      U.card*n + (S.filter fun i => (A i ∩ U).card = 0).card*a ≤ S.card*a ∧
      V.card*n + (∑ i ∈ S,
        let u := (A i ∩ U).card
        let v := (A i ∩ V).card
        if u = 0 then max a (b-v*a) else if b < (v+1)*a then 0 else b-v*a) ≤ S.card*b ∧
      (∀ G ⊆ S, is_ejr_cohesive_group A a 2 G → ∃ i ∈ G, 2 ≤ (A i ∩ U).card) ∧
      (∀ r, b < r*a → ∀ G ⊆ S, is_ejr_cohesive_group A b r G → ∃ i ∈ G, r ≤ (A i ∩ V).card)) := by
  intro hypothesis
  obtain ⟨n,m,a,b,A,S,hn,ha,hab,hb,_,five,small,cap,bad⟩ :=
    ejr_no_uniform_zero_reserve 1 (by decide)
  have hs (r : ℕ) (hr : 1 ≤ r) (G : Finset (Fin n)) (gs : G ⊆ S)
      (hG : is_ejr_cohesive_group A b r G) : r*a < 2*b :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (cap r hr G gs hG)) small
  obtain ⟨U,W,_,early,late,hU,hW⟩ := hypothesis A hn ha hab hb S hs
  have no := bad U W early hU (hW 5 five)
  rw [mul_one,mul_one] at no
  have pay : (S.filter fun i => (A i ∩ U).card = 0).card*a ≤
      ∑ i ∈ S, (let u := (A i ∩ U).card
                let v := (A i ∩ W).card
                if u = 0 then max a (b-v*a) else if b < (v+1)*a then 0 else b-v*a) := by
    rw [← smul_eq_mul,← sum_const,sum_filter]
    apply sum_le_sum
    intro i _
    dsimp
    split
    · exact le_max_left _ _
    · exact Nat.zero_le _
  rw [mul_comm b] at no
  exact (Nat.not_lt_of_ge ((Nat.add_le_add_left pay (W.card*n)).trans late)) no
