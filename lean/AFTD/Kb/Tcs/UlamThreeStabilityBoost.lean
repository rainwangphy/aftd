import AFTD.Prelude
import AFTD.Kb.Tcs.UlamThreeLocalStability
import AFTD.Kb.Tcs.UlamThreeProjectionCap
import AFTD.Kb.Tcs.UlamThreeShadowHoles
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ulam_three_stability_boost

Topic: combinatorics   Node: 9b119fbf6383

Provenance: helper lemma. IN-3904, OP-4544. Uniform stability for triple-sharing permutations, arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Theorem 1.2 and Section 6. See state/campaigns/ulam_three_anticode/stability.md and mixing.md. Uses the two-list argument in the same campaign.

There is a positive integer k such that the following implication holds for each positive integer D. Suppose for every m at least three, each family F of permutations with pairwise common subsequence length at least three and size at least m!/6 minus m!/D has at most m!/k members outside some order on three labels. Equivalently the hypothesis asks for a subset V of three labels, an order given by a permutation b, and a subfamily G of F following that order on V such that k times the number omitted is at most m!. Then with K=k+D, for every n at least three and every family F of permutations on n labels with pairwise common subsequence length at least three there is a set V of three labels and a permutation b such that K times the size of F plus the number of its members failing to induce the order of b on V is at most K times n!/6.
-/

open Finset UBound
open scoped Classical

theorem ulam_three_stability_boost :
    ∃ k : ℕ, 0 < k ∧ ∀ D : ℕ, 0 < D →
    (∀ m : ℕ, 3 ≤ m →
    ∀ F : UBound.Fam m, UBound.Anti F (m-3) →
      D * m.descFactorial (m-3) ≤ D * F.card + m.factorial →
      ∃ (V : UBound.Pool m) (b : UBound.Word m) (G : UBound.Fam m),
        V.card = 3 ∧ G ⊆ F ∧ (∀ g ∈ G, UBound.Same g b V) ∧
        k * (F.card - G.card) ≤ m.factorial) →
    let K := k + D
    ∀ n : ℕ, 3 ≤ n →
    ∀ F : UBound.Fam n, UBound.Anti F (n-3) →
      ∃ (V : UBound.Pool n) (b : UBound.Word n),
        V.card = 3 ∧
        K * F.card + (F \ UBound.cylinder b (Finset.univ \ V)).card ≤
          K * n.descFactorial (n-3) := by
  obtain ⟨M,mp,localEst⟩ := ulam_three_local_stability 1
  let k := 12*M+1
  refine ⟨k,by unfold k; omega,?_⟩
  intro D hp test K n hn F anti
  have kz : 0 < k := by unfold k; omega
  have kp : 0 < K := by unfold K; omega
  let T := n.descFactorial (n-3)
  have tid : 6*T = n.factorial := by
    have h := Nat.factorial_mul_descFactorial (Nat.sub_le n 3)
    rw [show n-(n-3) = 3 by omega] at h
    exact h
  have tp : 0 < T := by have h := Nat.factorial_pos n; omega
  by_cases high : K*T ≤ K*F.card + n.factorial
  · have small (r : ℕ) (rk : r ≤ K) : r*T ≤ r*F.card + n.factorial := by
      by_cases h : T ≤ F.card
      · exact (Nat.mul_le_mul_left r h).trans (Nat.le_add_right _ _)
      have step := Nat.mul_le_mul_right (T-F.card) rk
      rw [Nat.mul_sub,Nat.mul_sub] at step
      omega
    obtain ⟨V,b,G,v3,sub,fixG,ex⟩ := test n hn F anti (small D (by unfold K; omega))
    let C := cylinder b (univ \ V)
    have gv : G ⊆ C := by
      intro g hg
      rw [show C = cylinder b (univ \ V) from rfl,mem_cylinder,
        show (univ : Pool n) \ (univ \ V) = V by ext; simp]
      exact fixG g hg
    have csize : C.card = T := by
      rw [show C = cylinder b (univ \ V) from rfl,card_cylinder,
        card_sdiff_of_subset (subset_univ _),v3]
      simp [T]
    have short : M*(C \ F).card < C.card := by
      have z := card_le_card (subset_inter gv sub)
      have z' := card_sdiff_add_card_inter C F
      have z'' := Nat.mul_le_mul_left k (show (C \ F).card + G.card ≤ T by omega)
      have g := card_le_card sub
      have low := small k (by unfold K; omega)
      rw [Nat.mul_add] at z''
      rw [Nat.mul_sub] at ex
      have bound : k*(C \ F).card ≤ 12*T := by omega
      by_contra! bad
      have bp : 0 < (C \ F).card := by
        by_contra! h
        rw [Nat.eq_zero_of_le_zero h,mul_zero] at bad
        omega
      unfold k at bound
      nlinarith
    have fc := localEst n hn F (ulam_three_projection_cap hn F anti) V v3 b short
    change F.card + 1 * (F \ C).card ≤ T at fc
    rw [one_mul] at fc
    refine ⟨V,b,v3,?_⟩
    have step := Nat.mul_le_mul_left K fc
    rw [Nat.mul_add] at step
    have pos := Nat.le_mul_of_pos_left (F \ C).card kp
    change K*F.card + (F \ C).card ≤ K*T
    omega
  obtain ⟨V,_,hv⟩ := exists_subset_card_eq (show 3 ≤ (univ : Pool n).card by simpa using hn)
  let b : Word n := Equiv.refl _
  refine ⟨V,b,hv,?_⟩
  have few : (F \ cylinder b (univ \ V)).card ≤ n.factorial := by
    simpa [UBound.Word,Fintype.card_perm] using
      (card_le_univ (F \ cylinder b (univ \ V)))
  change _ ≤ K*T
  omega
