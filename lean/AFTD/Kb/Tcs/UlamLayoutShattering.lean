import AFTD.Prelude
import AFTD.Kb.Tcs.UlamIndependentTransversal
import AFTD.Kb.Tcs.UlamShortDegree
import AFTD.Kb.Tcs.UlamCanonicalLayoutDensity
import AFTD.Kb.Tcs.UlamDoubleLayoutTransport
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# ulam_layout_shattering

Topic: combinatorics   Node: 1e211e12c9e2

Provenance: helper lemma. IN-4048, OP-4544. Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. Compare shattering by orders in arXiv:2112.01946 and independent transversals in arXiv:1811.02687. See state/campaigns/ulam_anticode_conjecture/shatter-4048.md

For t≤n and h!≥4 binom(n,h) (t−1)^(2n) there is a family B of permutations with pairwise common subsequences of length at least t and at most binom(n,h) n! / h! rows when h≤n. For every set S of h labels and every permutation p, some member of B places every label outside S in exactly its position in p. The formal upper bound is binom(n,h) times the falling factorial from n of length n−h, also valid when h>n.
-/

set_option maxHeartbeats 1200000
open UBound Finset UGapSpin

namespace UPacked
variable {n t : ℕ}

lemma capacity (S : Pool n) (p : Word n) (hp : p ∈ reps S) :
    (line S univ p).card = S.card.factorial := by
  have eq : line S univ p = UGapMass.up S {p} := by
    ext w
    simp only [mem_line, UGapMass.mem_up, mem_singleton, mem_univ, true_and]
    constructor
    · intro e
      exact (UGapMass.same e.symm).trans (UGapMass.fix hp)
    · intro e
      rw [← e]
      exact UGapMass.agree S w
  rw [eq, UGapMass.card_up _ _ (singleton_subset_iff.mpr hp), card_singleton, one_mul]

lemma flip {a b : Word n} (tn : t ≤ n) (h : ulam_lcs n a b < t) :
    ulam_lcs n b a < t := by
  have e := UBound.dist_symm a b univ
  rw [dist_univ, dist_univ] at e
  omega

lemma diagonal (a : Word n) (tn : t ≤ n) : t ≤ ulam_lcs n a a := by
  have h := dist_le (Same.refl a ((univ : Pool n) \ ∅))
  rw [dist_univ, card_empty] at h
  omega

abbrev Idx (n : ℕ) := Σ _ : Pool n, Word n
noncomputable def requests (n h : ℕ) : Finset (Idx n) :=
  ((univ : Pool n).powersetCard h).sigma reps

lemma size_requests (n h : ℕ) :
    (requests n h).card = n.choose h * n.descFactorial (n-h) := by
  unfold requests
  rw [card_sigma]
  have eq (S : Pool n) (hs : S ∈ (univ : Pool n).powersetCard h) :
      (reps S).card = n.descFactorial (n-h) := by rw [size_reps, (mem_powersetCard.mp hs).2]
  rw [sum_congr rfl eq, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]

end UPacked
open UPacked

theorem ulam_layout_shattering {n t h : ℕ} (tn : t ≤ n)
    (room : 4 * (n.choose h * (t-1)^(2*n)) ≤ h.factorial) :
    ∃ B : Fam n, Anti B (n-t) ∧ B.card ≤ n.choose h * n.descFactorial (n-h) ∧
      ∀ S : Pool n, S.card = h → ∀ p : Word n, ∃ b ∈ B, ∀ x ∉ S, pos p x = pos b x := by
  classical
  let I := requests n h
  let A (i : Idx n) := line i.1 univ i.2
  let bad (_ : Idx n) (a : Word n) (_ : Idx n) (b : Word n) := ulam_lcs n a b < t
  have symm (i a j b) : bad i a j b → bad j b i a := flip tn
  have size (i) (hi : i ∈ I) : (A i).card = h.factorial := by
    obtain ⟨hs,hr⟩ := mem_sigma.mp hi
    rw [show A i = line i.1 univ i.2 by rfl, capacity _ _ hr, (mem_powersetCard.mp hs).2]
  have deg (i) (_ : i ∈ I) (a) (_ : a ∈ A i) :
      (∑ j ∈ I, ((A j).filter (fun b => bad i a j b)).card) ≤ n.choose h * (t-1)^(2*n) := by
    let X := univ.filter fun b : Word n => ulam_lcs n a b < t
    have eq (j : Idx n) : (A j).filter (fun b => bad i a j b) = line j.1 X j.2 := by
      ext b
      simp only [A, X, bad, mem_filter, mem_line, mem_univ, true_and, and_comm]
    simp_rw [eq]
    unfold I requests
    rw [Finset.sum_sigma]
    simp only [UGapSpin.total, sum_const, smul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (ulam_short_degree a)
  obtain ⟨f,hf,ok⟩ := ulam_independent_transversal I A bad symm size deg (Nat.factorial_pos _) room
  refine ⟨I.image f, ?_, card_image_le.trans_eq (size_requests _ _), ?_⟩
  · intro a ha b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    have le : t ≤ ulam_lcs n (f i) (f j) := by
      by_cases e : i = j
      · rw [e]
        exact UPacked.diagonal _ tn
      exact le_of_not_gt (ok _ hi _ hj e)
    omega
  intro S hs p
  obtain ⟨q,hq,eq⟩ := rep_full S p
  have hit : (⟨S,q⟩ : Idx n) ∈ I :=
    mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hq⟩
  exact ⟨_,mem_image_of_mem f hit,eq.trans (mem_line.mp (hf _ hit)).2⟩
