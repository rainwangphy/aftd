import AFTD.Prelude
import AFTD.Kb.Tcs.UlamCubicStructure
import AFTD.Kb.Tcs.UlamLiftedBallStrict
import AFTD.Kb.Tcs.UlamPolynomialAnticode
import AFTD.Kb.Tcs.UlamLcs
import AFTD.Kb.Tcs.UlamDistanceWitness

/-!
# ulam_cubic_anticode

Topic: combinatorics   Node: 765d707a0f1a

Provenance: original. Related work: IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Strengthens the sufficient condition in ulam_polynomial_anticode with a second range n>2^601 d³. The published sufficient threshold is 2^{d+O(d^{2/3})}.

For every positive integer n and natural d≤n such that n is strictly greater than the minimum of 2^50 d^6 and 2^601 d^3, the greatest cardinality of a family F of permutations of n symbols such that each pair has longest common subsequence length at least n−d is the falling factorial n!/(n−d)!. This includes attainment. If d+2<n, every such family of that cardinality consists exactly of all permutations whose relative order on a fixed subset of n−d symbols agrees with a fixed reference permutation. Each permutation sends positions to symbols, so its inverse gives the position of a symbol.
-/

namespace UBound
open Finset
variable {n d : ℕ}

lemma quad3 (d : ℕ) : 4*d^2 ≤ cubeCut d := by
  by_cases h : d = 0
  · simp [cubeCut,h]
  have f := cubeBig (show 0 < d by omega)
  rw [mul_assoc, ← pow_two] at f
  omega

lemma beyond3 (hd : 0 < d) (hn : 2 * cubeCut d < n) :
    cubeCut d * n^(d-1) < n.descFactorial d := by
  have np : 0 < n := by omega
  have pw : 0 < n^(d-1) := by positivity
  have low : 2 * (cubeCut d * n^(d-1)) < n^d := by
    calc
      _ = (2 * cubeCut d) * n^(d-1) := (mul_assoc _ _ _).symm
      _ < n * n^(d-1) := Nat.mul_lt_mul_of_pos_right (by omega) pw
      _ = n^d := by rw [← pow_succ', show d - 1 + 1 = d by omega]
  have a := quad3 d
  have high := desc_lower (n := n) (d := d) (by omega)
  omega

lemma at_target3 (F : Fam n) (anti : Anti F d) (big : n.descFactorial d ≤ F.card)
    (hn : 2 * cubeCut d < n) :
    ∃ Q : Pool n, ∃ b : Word n, Q.card = d ∧ F = cylinder b Q := by
  have room : 4*d^2 < n := by have := quad3 d; omega
  obtain ⟨Q,h,b,eq,hf⟩ : ∃ Q : Pool n, ∃ h : ℕ, ∃ b : Word n,
      Q.card + 2*h = d ∧ ∀ a ∈ F, dist a b (univ \ Q) ≤ h := by
    by_cases hd : d = 0
    · subst d
      rw [Nat.descFactorial_zero] at big
      obtain ⟨b,hb⟩ := card_pos.mp (show 0 < F.card from big)
      refine ⟨∅,0,b,by simp,?_⟩
      intro a ha
      rw [sdiff_empty]
      exact dist_of_lcs (anti a ha b hb)
    have dp : 0 < d := by omega
    exact ulam_cubic_structure F dp (show cubeCut d ≤ n by omega) anti ((beyond3 dp hn).trans_le big)
  have hz : h = 0 := by
    by_contra bad
    exact (not_lt_of_ge big) (ulam_lifted_ball_strict F b Q (h := h) (by omega) eq room hf)
  have hq : Q.card = d := by omega
  refine ⟨Q,b,hq,eq_of_subset_of_card_le ?_ ?_⟩
  · intro a ha
    obtain ⟨U,_,eu,same⟩ := deletion a b (univ \ Q)
    have le := hf a ha
    have u0 : U = ∅ := card_eq_zero.mp (by omega)
    rw [u0, sdiff_empty] at same
    exact mem_cylinder.mpr same
  · rw [card_cylinder, hq]
    exact big

end UBound

open Finset UBound

theorem ulam_cubic_anticode (n d : ℕ) (hn : 1 ≤ n) (hd : d ≤ n)
    (ht : min (2^50 * d^6) (2^601 * d^3) < n) :
    let ok := fun F : Finset (Equiv.Perm (Fin n)) =>
      ∀ π ∈ F, ∀ σ ∈ F, n - d ≤ ulam_lcs n π σ
    IsGreatest {s : ℕ | ∃ F : Finset (Equiv.Perm (Fin n)), ok F ∧ F.card = s}
      (n.descFactorial d) ∧
    (d + 2 < n → ∀ F : Finset (Equiv.Perm (Fin n)), ok F →
      F.card = n.descFactorial d →
      ∃ (A : Finset (Fin n)) (τ : Equiv.Perm (Fin n)), A.card = n - d ∧
        ∀ π : Equiv.Perm (Fin n), π ∈ F ↔
          ∀ x ∈ A, ∀ y ∈ A, (π.symm x < π.symm y ↔ τ.symm x < τ.symm y)) := by
  classical
  rcases min_lt_iff.mp ht with e | ht
  · exact ulam_polynomial_anticode n d hn hd e
  have th : 2 * cubeCut d < n := by
    rw [cubeCut, ← mul_assoc, ← pow_succ']
    exact ht
  obtain ⟨Q,_,hq⟩ := Finset.exists_subset_card_eq
    (show d ≤ (univ : Pool n).card by simpa using hd)
  let b : Word n := Equiv.refl _
  have size : (cylinder b Q).card = n.descFactorial d := by rw [card_cylinder,hq]
  refine ⟨⟨⟨cylinder b Q,anti_cylinder b Q hq,size⟩,?_⟩,?_⟩
  · rintro s ⟨F,hf,rfl⟩
    by_contra! bad
    obtain ⟨D,a,e,r⟩ := at_target3 F hf bad.le th
    rw [r, card_cylinder, e] at bad
    exact (lt_irrefl _) bad
  · intro _ F hf eq
    obtain ⟨D,a,e,r⟩ := at_target3 F hf eq.ge th
    refine ⟨univ \ D,a,?_,?_⟩
    · rw [card_sdiff_of_subset (subset_univ D), card_univ, Fintype.card_fin, e]
    intro π
    rw [r]
    exact mem_cylinder
