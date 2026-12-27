import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserve
import AFTD.Kb.GameTheoryEconomics.EjrFutureReserveStep
import AFTD.Kb.GameTheoryEconomics.EjrOfFutureReserve
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_completion_from_reserve

Topic: social_choice   Node: 98f2f9aafcbf

Provenance: helper lemma. Supporting work on OP-22, arXiv:2007.01795 open question 2. Fixed-target reserve criterion inspired by the greedy justified candidate rule of arXiv:2302.01989, proof of Proposition 7.

For a nonempty electorate, any committee of size at most t with a reserve for t can be extended to a size-t EJR committee, provided t does not exceed the number of candidates.
-/

open Finset

theorem ejr_completion_from_reserve {n m t : ℕ} (A : Fin n → Finset (Fin m))
    (W : Finset (Fin m)) (hn : 0 < n) (hw : W.card ≤ t) (ht : t ≤ m)
    (pay : ejr_future_reserve A W t) :
    ∃ V : Finset (Fin m), W ⊆ V ∧ is_ejr_committee A t V := by
  have grow (k : ℕ) (lo : W.card ≤ k) (hi : k ≤ t) :
      ∃ V : Finset (Fin m), W ⊆ V ∧ V.card = k ∧ ejr_future_reserve A V t := by
    induction k, lo using Nat.le_induction with
    | base => exact ⟨W,Subset.rfl,rfl,pay⟩
    | succ k hk ih =>
      obtain ⟨V,sub,size,b⟩ := ih (by omega)
      obtain ⟨c,hc,ok⟩ := ejr_future_reserve_step A V hn (by omega) ht b
      exact ⟨insert c V,sub.trans (subset_insert _ _),by rw [card_insert_of_notMem hc,size],ok⟩
  obtain ⟨V,sub,hv,b⟩ := grow t hw le_rfl
  exact ⟨V,sub,ejr_of_future_reserve A V hn hv b⟩
