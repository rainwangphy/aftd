import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SumColorCost
import AFTD.Kb.GameTheoryEconomics.SlowColorIndependentLayer
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# slow_color_sparse_core_reduction

Topic: combinatorial_games   Node: 3e9a5e9db4a1

Provenance: helper lemma. Reduction for sum_color_cost_degenerate_sharp, OP-4562, Hexagon 2612.07336v1 Question 7.1.

To obtain the sharp slow-color cost bound at k it suffices to establish it on every nonempty state S with the following expansion property. For every nonempty independent X in S and disjoint neighbor cover P in S of maximum incidence d per member of X, every positive integer m satisfies k m |X| < 2 d |X| + 2 (m−1)(m+d−1) |P|.
-/

open Finset in
theorem slow_color_sparse_core_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (core : ∀ (S : Finset V), S.Nonempty →
      (∀ X P : Finset V, X ⊆ S → X.Nonempty → P ⊆ S → Disjoint X P →
        G.IsIndepSet (X : Set V) → (∀ x ∈ X, ∀ y ∈ S, G.Adj y x → y ∈ P) →
        ∀ d m : ℕ, 0 < m → (∀ x ∈ X, (P.filter fun y => G.Adj y x).card ≤ d) →
          k*m*X.card < 2*d*X.card + 2*(m-1)*(m+d-1)*P.card) →
      2 * sumColorCost.aux G S.card S le_rfl ≤ (k+2)*S.card) :
    2 * sumColorCost G ≤ (k+2) * Fintype.card V := by
  classical
  have main (S : Finset V) :
      2 * sumColorCost.aux G S.card S le_rfl ≤ (k+2)*S.card := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      by_cases hs : S = ∅
      · subst S
        simp [sumColorCost.aux]
      apply Classical.byContradiction
      intro bad
      have no := mt (core S (nonempty_iff_ne_empty.mpr hs)) bad
      push Not at no
      obtain ⟨X,P,xs,xe,ps,dj,ind,cover,d,m,hm,deg,ineq⟩ := no
      have h := ih (S \ X) (sdiff_ssubset xs xe)
      have l := slow_color_independent_layer G X P d m hm ind dj deg S.card S le_rfl cover
        (S \ X).card le_rfl
      rw [inter_eq_right.mpr xs,inter_eq_right.mpr ps] at l
      apply bad
      apply le_of_mul_le_mul_left _ hm
      have c := card_sdiff_add_card_eq_card xs
      nlinarith only [ineq, l, Nat.mul_le_mul_left m h, congrArg (m*(k+2) * ·) c]
  have hu := main univ
  simpa only [sumColorCost,card_univ] using hu
