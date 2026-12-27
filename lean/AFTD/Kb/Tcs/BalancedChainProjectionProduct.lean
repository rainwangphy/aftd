import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainProjectionBound

/-!
# balanced_chain_projection_product

Topic: combinatorics   Node: 17a77b87443e

Provenance: original. Related work: OP-4444, arXiv:2612.39219 §§2, 6 and 7. The paper builds families from pairs of orders and gives a quadratic lower bound by treating each rank separately. The two projections here may come from a sparse set of pairs and may have varying sizes. The polynomial argument builds on balanced_chain_affine_cover, related to https://doi.org/10.4230/LIPIcs.ICALP.2019.72.

Let p be a prime with p at least 8. Let A and B be finite families of subsets of Fin p × Bool. Every S in A and every T in B has size between p/2 and 3p/2 inclusive. For every pair X, Y of subsets of Fin p × Bool, each of size p, assume there exist S in A and T in B with twice the cardinality of X intersect S plus the cardinality of T equal to twice the cardinality of Y intersect T plus the cardinality of S. Then p to the fifth power is at most the fourth power of the product of 16384, the cardinality of A and the cardinality of B.
-/

open Finset
set_option maxHeartbeats 1300000 in

theorem balanced_chain_projection_product {p : ℕ} [Fact p.Prime] (hp : 8 ≤ p)
    (A B : Finset (Finset (Fin p × Bool)))
    (left : ∀ S ∈ A, p ≤ 2*S.card ∧ 2*S.card ≤ 3*p)
    (right : ∀ T ∈ B, p ≤ 2*T.card ∧ 2*T.card ≤ 3*p)
    (hit : ∀ X Y : Finset (Fin p × Bool), X.card = p → Y.card = p →
      ∃ S ∈ A, ∃ T ∈ B, 2*(X ∩ S).card + T.card = 2*(Y ∩ T).card + S.card) :
    p^5 ≤ (16384 * A.card * B.card)^4 := by
  classical
  have size : (univ : Finset (Fin p × Bool)).card = 2*p := by simp [mul_comm]
  obtain ⟨X,_,hx⟩ := exists_subset_card_eq (show p ≤ (univ : Finset (Fin p × Bool)).card by omega)
  obtain ⟨S,hs,T,ht,_⟩ := hit X X hx hx
  have ha := card_pos.mpr (show A.Nonempty from ⟨S,hs⟩)
  have hb := card_pos.mpr (show B.Nonempty from ⟨T,ht⟩)
  by_cases large : p^2 ≤ 16384 * A.card * B.card
  · calc
      p^5 ≤ p^8 := Nat.pow_le_pow_right (by omega) (by decide)
      _ = (p^2)^4 := by ring
      _ ≤ _ := Nat.pow_le_pow_left large _
  have sa : 16384 * A.card < p^2 :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hb) (lt_of_not_ge large)
  have sb : 16384 * B.card < p^2 := by
    rw [mul_right_comm] at large
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_right _ ha) (lt_of_not_ge large)
  let u : Fin A.card ≃ ↥A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let v : Fin B.card ≃ ↥B := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  have cover (X Y : Finset (Fin p × Bool)) (hx : X.card = p) (hy : Y.card = p) :
      ∃ i j, 2*(X ∩ (u i).val).card + (v j).val.card =
        2*(Y ∩ (v j).val).card + (u i).val.card := by
    obtain ⟨s,h₁,t,h₂,e⟩ := hit X Y hx hy
    refine ⟨u.symm ⟨s,h₁⟩,v.symm ⟨t,h₂⟩,?_⟩
    simpa using e
  have h := balanced_chain_projection_bound hp hb sb (fun i => (u i).val) (fun j => (v j).val)
    (fun i => left _ (u i).property) cover
  have g := balanced_chain_projection_bound hp ha sa (fun j => (v j).val) (fun i => (u i).val)
    (fun j => right _ (v j).property) (by
      intro X Y hx hy
      obtain ⟨i,j,e⟩ := cover Y X hy hx
      exact ⟨j,i,e.symm⟩)
  have sq : (p^5)^2 ≤ ((16384 * A.card * B.card)^4)^2 := by
    calc
      _ = p^5 * p^5 := sq _
      _ ≤ (4198400 * A.card^5 * B.card^3) * (4198400 * B.card^5 * A.card^3) :=
        Nat.mul_le_mul h g
      _ = 4198400^2 * (A.card*B.card)^8 := by ring
      _ ≤ 16384^8 * (A.card*B.card)^8 := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity) sq
