import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamExtremalReplacement
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamTranslatedReplacement
import AFTD.Kb.Tcs.UlamMarkKernel
import AFTD.Kb.Tcs.UlamShortDegree
import AFTD.Kb.Tcs.UlamProjectLayoutLink
import AFTD.Kb.Tcs.UlamPeelColors
import AFTD.Kb.Tcs.UlamFoldPair
import AFTD.Kb.Tcs.UlamSupportProjection

/-!
# ulam_rare_disagreement

Topic: combinatorics   Node: 296bc11758b4

Provenance: helper lemma. IN-4082, OP-4544. arXiv:2403.02276 Conjecture 1, arXiv:2612.40620 Section 6. Extremal-generator approach using ulam_uniform_order_gap and ulam_extremal_replacement. See state/campaigns/ulam_anticode_conjecture/slices-4082.md. Experiment 104719.

Suppose t ≥ 3 and a set C contains at least half the n labels and at least 4(t−1)^4+8 labels. For a fixed permutation p, if each b in Q fails to share t labels in order with p on C, then n times the size of Q is at most n!.
-/

set_option maxHeartbeats 1600000
open Finset UBound UChoice UGapSpin UShadow

namespace UShadow

lemma block_power (r : ℕ) (hr : 4 ≤ r) : 4*r ≤ 2^r := by
  have aux (x : ℕ) : 4*(4+x) ≤ 2^(4+x) := by
    induction x with
    | zero => decide
    | succ x ih =>
      rw [Nat.add_succ,pow_succ]
      omega
  simpa only [Nat.add_sub_of_le hr] using aux (r-4)

lemma block_factorial {n t c : ℕ} (ht : 3 ≤ t) (large : 4*(t-1)^4+8 ≤ c)
    (cn : n ≤ 2*c) : n * (t-1)^(2*c) ≤ c.factorial := by
  let k := 2*(t-1)^4
  let r := c-k
  have ck : 2*k+8 ≤ c := by unfold k; omega
  have kr : k+r = c := by unfold r; omega
  have rk : k ≤ r := by omega
  have hr : 4 ≤ r := by omega
  have nr : n ≤ 2^r := (show n ≤ 4*r by omega).trans (block_power r hr)
  calc
    _ ≤ 2^r * (t-1)^(4*r) :=
      Nat.mul_le_mul nr (Nat.pow_le_pow_right (by omega) (by omega))
    _ = k^r := by unfold k; rw [mul_pow,pow_mul]
    _ ≤ (k+1)^r := Nat.pow_le_pow_left (by omega) _
    _ ≤ k.factorial * (k+1)^r := Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)
    _ ≤ (k+r).factorial := Nat.factorial_mul_pow_le_factorial
    _ = c.factorial := by rw [kr]

end UShadow

theorem ulam_rare_disagreement {n t : ℕ} (ht : 3 ≤ t) (C : Pool n)
    (large : 4*(t-1)^4+8 ≤ C.card) (cn : n ≤ 2*C.card) (p : Word n) (Q : Fam n)
    (bad : ∀ b ∈ Q, ¬ UPeel.meet p b C t) : n * Q.card ≤ n.factorial := by
  classical
  let e : Fin C.card ↪ Fin n :=
    ⟨fun i => (C.orderIsoOfFin rfl i).val,
      fun _ _ h => (C.orderIsoOfFin rfl).injective (Subtype.ext h)⟩
  have inside (i) : e i ∈ C := (C.orderIsoOfFin rfl i).property
  have short : Q.image (UGapRestrict.proj e) ⊆
      univ.filter fun a : Word C.card => ulam_lcs C.card (UGapRestrict.proj e p) a < t := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra! hit
    obtain ⟨S,_,sz,co⟩ := UShadow.meet_iff.mpr hit
    exact bad b hb ⟨S.image e,image_subset_iff.mpr (fun i _ => inside i),
      by rwa [card_image_of_injective _ e.injective],(UGapRestrict.same e S p b).mp co⟩
  have cap := (card_le_card short).trans (ulam_short_degree (t:=t) (UGapRestrict.proj e p))
  have le : C.card ≤ n := by simpa using card_le_univ C
  calc
    _ ≤ n * (n.descFactorial (n-C.card) * (t-1)^(2*C.card)) :=
      Nat.mul_le_mul_left n ((UChoice.project_cap e Q).trans (Nat.mul_le_mul_left _ cap))
    _ = n * (t-1)^(2*C.card) * n.descFactorial (n-C.card) := by
      rw [mul_comm (n.descFactorial _),mul_assoc]
    _ ≤ C.card.factorial * n.descFactorial (n-C.card) :=
      Nat.mul_le_mul_right _ (UShadow.block_factorial ht large cn)
    _ = n.factorial := UFold.factor le
