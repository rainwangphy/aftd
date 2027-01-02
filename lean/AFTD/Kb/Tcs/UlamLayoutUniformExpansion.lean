import AFTD.Prelude
import AFTD.Kb.Tcs.UlamLayoutPowers
import AFTD.Kb.Tcs.UlamLayoutNeighborExpansion
import AFTD.Kb.Tcs.UlamLayoutOrderApproximation
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamLayoutExpansionThin
import AFTD.Kb.Tcs.UlamTraceIsoperimetry
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamMergeOrders
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_layout_uniform_expansion

Topic: combinatorics   Node: b258619fb414

Provenance: original. Related work: IN-3959, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. See state/campaigns/ulam_anticode_conjecture/powers-3959.md

For every natural t≥39 there exists a positive natural K such that for every n, every S of t marks and every pair A,B of layout sets satisfying UGapOrbit.Forces S A B, if 2 times A.card is at most n.descFactorial (n−t), then (K+1) times A.card is at most K times B.card. The forcing condition says B contains all linked neighbors of A.
-/

set_option maxHeartbeats 900000
namespace UGapPower
open UBound UGapNeighbors UGapOrbit UGapSpin UGapMass UVote Finset

lemma real_expand {t M : ℕ} (exp : UGapNeighbors.Expansion t 2 M)
    {n : ℕ} {S : Pool n} (st : S.card = t) {A B : Fam n} (f : UGapOrbit.Forces S A B)
    (small : (M:ℝ)*density (up S B) < 1) :
    2*density (up S A) ≤ density (up S B) := by
  have rp := UGapOrbit.positive S
  rw [ulam_canonical_layout_density S B f.2.1,← mul_div_assoc,div_lt_iff₀ rp,one_mul] at small
  rw [ulam_canonical_layout_density S A f.1,ulam_canonical_layout_density S B f.2.1,
    ← mul_div_assoc,div_le_div_iff_of_pos_right rp]
  rw [size_reps,st] at small
  exact_mod_cast exp n S st A f.1 B f.2.1 f.2.2 (by exact_mod_cast small)

lemma amplify {a b x y C M : ℝ} {r : ℕ} (mp : 0 < M) (cp : 0 < C) (r2 : 2*M ≤ 2^r)
    (ap : 0 ≤ a) (sm : 2*a ≤ 1) (le : a ≤ b)
    (zero : M*b < 1 → 2*a ≤ b)
    (one : M*y < 1 → 2*x ≤ y)
    (lo : a^r - C*(b-a) ≤ x)
    (hi : y ≤ a^r + C*(b-a)) :
    a ≤ (1 + 3*(2*M)^r*C)*(b-a) := by
  have free := mul_nonneg (show 0 ≤ 3*(2*M)^r*C by positivity) (sub_nonneg.mpr le)
  by_cases good : 2*a ≤ b
  · linarith
  have u : 1 ≤ M*b := le_of_not_gt fun h => good (zero h)
  have am : 1 ≤ (2*M)*a := by nlinarith [mul_lt_mul_of_pos_left (lt_of_not_ge good) mp]
  have enough : 1 ≤ (2*M)^r * a^r := by
    rw [← mul_pow]
    exact one_le_pow₀ am
  have upper : 2*M * a^r ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right r2 (pow_nonneg ap r)).trans ?_
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) sm
  have bill : a^r ≤ 3*C*(b-a) := by
    by_contra! small
    have narrow : M*y < 1 := by
      linarith only [upper,mul_lt_mul_of_pos_left small mp,mul_le_mul_of_nonneg_left hi mp.le]
    linarith only [lo,hi,one narrow,small]
  linarith only [enough,sm,le,mul_le_mul_of_nonneg_left bill (show 0 ≤ (2*M)^r by positivity)]

end UGapPower
open Finset UBound UGapOrbit UGapSpin UGapMass UVote

theorem ulam_layout_uniform_expansion (t : ℕ) (ht : 39 ≤ t) :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, ∀ S : Pool n, S.card = t →
      ∀ A B : Fam n, UGapOrbit.Forces S A B → 2*A.card ≤ n.descFactorial (n-t) →
        (K+1)*A.card ≤ K*B.card := by
  obtain ⟨M,mp,exp⟩ := ulam_layout_neighbor_expansion t ht 2 (by decide)
  let r := 2*M
  obtain ⟨C,cp,power⟩ := ulam_layout_powers t ht r
  have m : (0:ℝ) < M := by exact_mod_cast mp
  have enough : 2*(M:ℝ) ≤ 2^r := by exact_mod_cast (show 2*M ≤ 2^(2*M) from Nat.lt_two_pow_self.le)
  obtain ⟨K,lk⟩ := exists_nat_gt (1+3*(2*(M:ℝ))^r*C)
  have kp : (0:ℝ) < K := lt_trans (by positivity) lk
  refine ⟨K,by exact_mod_cast kp,?_⟩
  intro n S st A B f sm
  obtain ⟨le,N,T,X,Y,ts,g,lo,hi⟩ := power n S st A B f
  have rp := UGapOrbit.positive S
  have small : 2*density (up S A) ≤ 1 := by
    rw [ulam_canonical_layout_density S A f.1,← mul_div_assoc,div_le_iff₀ rp,one_mul,size_reps,st]
    exact_mod_cast sm
  have gain := UGapPower.amplify m cp enough (UGapPower.unit (up S A)).1 small le
    (UGapPower.real_expand exp st f) (UGapPower.real_expand exp ts g) lo hi
  have lim := gain.trans (mul_le_mul_of_nonneg_right lk.le (sub_nonneg.mpr le))
  have pay : ((K:ℝ)+1)*density (up S A) ≤ K*density (up S B) := by linarith
  rw [ulam_canonical_layout_density S A f.1,ulam_canonical_layout_density S B f.2.1,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff_of_pos_right rp] at pay
  exact_mod_cast pay
