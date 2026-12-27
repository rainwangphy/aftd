import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_of_future_reserve

Topic: social_choice   Node: c92aaf082803

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

For a positive electorate a size-t committee with a reserve at t satisfies EJR at t.
-/

open Finset

theorem ejr_of_future_reserve {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (hn : 0 < n) (hw : W.card = t)
    (pay : ejr_future_reserve A W t) : is_ejr_committee A t W := by
  classical
  obtain ⟨D,d,q,budget,rate⟩ := pay
  refine ⟨hw,?_⟩
  intro l hl G co
  have p := lt_of_lt_of_le (Nat.mul_pos hl hn) co.1
  have ht : 0 < t := Nat.pos_of_ne_zero (fun e => by simp [e] at p)
  have hg : G.Nonempty := card_pos.mp (Nat.pos_of_ne_zero (fun e => by simp [e] at p))
  by_contra! bad
  obtain ⟨i,hi⟩ := hg
  have small := rate l hl G co bad i hi
  rw [hw] at budget
  have z : (∑ j, q j) = 0 := Nat.eq_zero_of_not_pos (by
    intro h
    have := Nat.mul_pos h ht
    omega)
  have qi : q i = 0 := by
    have := single_le_sum (f := q) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  rw [qi,mul_zero,zero_add] at small
  exact (Nat.not_lt_of_le small) (Nat.mul_lt_mul_of_pos_right (bad i hi) d)
