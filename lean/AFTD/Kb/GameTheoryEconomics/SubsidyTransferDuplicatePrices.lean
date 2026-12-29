import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidyTwoSlotExchange

/-!
# subsidy_transfer_duplicate_prices

Topic: fair_division   Node: bfda1feeb5aa

Provenance: helper lemma. OP-4525, IN-3117. Transfer comparisons, experiment 86575 and state/campaigns/subsidy3117/session3/transfer/NOTES.md.

H(z,u,v) is a real assignment optimum with two distinct slots occupied by columns u and v and the remaining table depending on z. Suppose it is invariant under interchanging the first two columns. With C a surviving pair, B a donor, x retained and y omitted, assume H(C,y,x) is strictly below H(C,B,x) and at most H(y,B,x). Let E be a new column bounded pointwise by y. Then H(C,E,E) and H(E,C,C) are both at most H(C,y,B), with respective savings at least H(C,B,x)−H(C,y,x) and H(y,B,x)−H(C,y,x). These are the two possible kinds of duplicated pair after a transfer.
-/

theorem subsidy_transfer_duplicate_prices {n : ℕ} (a b : Fin n) (hab : a ≠ b)
    (w : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (H : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hs : ∀ z u v, H z u v = H u z v)
    (C B x y E : Fin n → ℝ)
    (hE : ∀ i, E i ≤ y i)
    (hbad : H C y x < H C B x)
    (hworst : H C y x ≤ H y B x) :
    let W := fun (z u v : Fin n → ℝ) (π : Equiv.Perm (Fin n)) =>
      (∑ j, if j = a ∨ j = b then 0 else w z j (π j)) + u (π a) + v (π b)
    (∀ z u v, (∀ π, W z u v π ≤ H z u v) ∧ ∃ π, H z u v = W z u v π) →
      max (H C E E) (H E C C) ≤ H C y B ∧
      H C E E + (H C B x - H C y x) ≤ H C y B ∧
      H E C C + (H y B x - H C y x) ≤ H C y B := by
  intro W hmax
  have mono (z u v s t : Fin n → ℝ) (hu : ∀ i, u i ≤ s i) (hv : ∀ i, v i ≤ t i) :
      H z u v ≤ H z s t := by
    obtain ⟨π,hπ⟩ := (hmax z u v).2
    rw [hπ]
    refine le_trans ?_ ((hmax z s t).1 π)
    exact add_le_add (add_le_add le_rfl (hu (π a))) (hv (π b))
  have first := subsidy_two_slot_exchange a b hab (w C) (H C) (hmax C) y y B x
  rw [add_comm (H C y x) (H C y B), max_self] at first
  have second := subsidy_two_slot_exchange a b hab (w y) (H y) (hmax y) C C B x
  rw [add_comm (H y C x) (H y C B), max_self, hs y C B, hs y C x] at second
  have newPair := mono C E E y y hE hE
  have oldPair : H E C C ≤ H y C C := by
    rw [hs E C C, hs y C C]
    exact mono C E C y C hE (fun _ => le_rfl)
  refine ⟨max_le ?_ ?_, ?_, ?_⟩
  · linarith only [newPair, first, hbad]
  · linarith only [oldPair, second, hworst]
  · linarith only [newPair, first]
  · linarith only [oldPair, second]
