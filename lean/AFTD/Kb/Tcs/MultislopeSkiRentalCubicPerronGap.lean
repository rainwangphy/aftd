import AFTD.Prelude
import AFTD.Kb.Tcs.SkiPredecessorLogThresholdBudget
import AFTD.Kb.Tcs.SkiPredecessorThresholdLocalization
import AFTD.Kb.Tcs.SkiPredecessorCubicThresholdPacking
import AFTD.Kb.Tcs.C

/-!
# multislope_ski_rental_cubic_perron_gap

Topic: online_algorithms   Node: 4285a442189d

Provenance: formalization of a published result. Source: Tylor Meng, Multislope Ski Rental: The Deterministic Ratio Tends to 4, and How Fast, arXiv:2612.13287, Conjecture 7.1 (equivalent spectral formulation immediately following it), Definitions 6.1 and 6.4, Lemma 6.6 and Theorem 6.7. https://arxiv.org/pdf/2612.13287#page=25

There exists an absolute real c>0 such that the following holds for every integer m≥1. Take maps p,q from natural numbers to natural numbers, with p(0)=0, p(m)=m, p nondecreasing on 0 through m and p(j)<j for 1≤j<m. For 0≤i<m, q(i) is the least j in {1,...,m} with p(j)>i. Let d and A be real sequences indexed by the natural numbers, and let r be any positive real. Suppose A(0)=0, d(j)>0 for 1≤j≤m, r A(j)=(r+1) A(p(j))+d(j) for 1≤j<m, and r d(i+1)=A(i)+d(q(i)) for 0≤i<m. Then m²(3−r)³≥c. There are no restrictions on unused sequence entries.
-/

namespace SkiTable
set_option maxHeartbeats 1600000

lemma block (n : ℕ) : ∃ N : ℕ, 0 < N ∧ n < N^3 ∧ N^3 ≤ 8*(n+1) := by
  have ex : ∃ k : ℕ, n < k^3 := ⟨n+1, by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) (n+1)
    omega⟩
  let N := Nat.find ex
  have bn : n < N^3 := Nat.find_spec ex
  have np : 0 < N := by
    by_contra! h
    simp [show N=0 by omega] at bn
  refine ⟨N,np,bn,?_⟩
  by_cases h : N = 1
  · rw [h]
    norm_num
    omega
  have b : (N-1)^3 ≤ n := not_lt.mp (Nat.find_min ex (show N-1 < N by omega))
  have c := Nat.pow_le_pow_left (show N ≤ 2*(N-1) by omega) 3
  rw [mul_pow] at c
  omega

lemma final_gap (s : Data) :
    1 / (64*100^6 : ℝ) ≤ ((s.n:ℝ)+1)^2 * (3-s.r)^3 := by
  obtain ⟨N,np,b,h⟩ := block s.n
  have hp : 0 < (N:ℝ) := by positivity
  have low : (1/(100*(N:ℝ)))^2 ≤ 3-s.r := by
    by_contra! small
    exact b.not_ge (ski_predecessor_cubic_threshold_packing s N np (by linarith))
  have tall : (N:ℝ)^3 ≤ 8*((s.n:ℝ)+1) := by exact_mod_cast h
  have tall' : ((N:ℝ)^3/8)^2 ≤ ((s.n:ℝ)+1)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [tall]) 2
  calc
    _ = ((N:ℝ)^3/8)^2 * ((1/(100*(N:ℝ)))^2)^3 := by field_simp; ring
    _ ≤ _ := mul_le_mul tall' (pow_le_pow_left₀ (by positivity) low 3)
      (by positivity) (by positivity)

end SkiTable

theorem multislope_ski_rental_cubic_perron_gap :
    ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ), 1 ≤ m →
    ∀ (p q : ℕ → ℕ), p 0 = 0 → p m = m →
    (∀ j, 0 < j → j < m → p j < j) →
    (∀ i j, i ≤ j → j ≤ m → p i ≤ p j) →
    (∀ i, i < m → 1 ≤ q i ∧ q i ≤ m ∧ i < p (q i) ∧
      ∀ j, 1 ≤ j → j < q i → p j ≤ i) →
    ∀ (d A : ℕ → ℝ) (r : ℝ), 0 < r → A 0 = 0 →
    (∀ j, 1 ≤ j → j ≤ m → 0 < d j) →
    (∀ j, 1 ≤ j → j < m → r * A j = (r + 1) * A (p j) + d j) →
    (∀ i, i < m → r * d (i+1) = A i + d (q i)) →
      c ≤ (m : ℝ)^2 * (3 - r)^3 := by
  refine ⟨1/(64*100^6), by norm_num, ?_⟩
  intro m hm p q _ _ hp hmono hq d A r hr hA hd ha hb
  cases m with
  | zero => omega
  | succ n =>
    have dual (i j : ℕ) (hi : i ≤ n) (hj : j < n) :
        i < p (j+1) ↔ q i - 1 ≤ j := by
      obtain ⟨h1,h2,h3,h4⟩ := hq i (Nat.lt_succ_of_le hi)
      constructor
      · intro h
        by_contra! bad
        have := h4 (j+1) (by omega) (by omega)
        omega
      intro h
      exact h3.trans_le (hmono (q i) (j+1) (by omega) (by omega))
    let s : SkiTable.Data := {
      n := n
      p := p
      T := fun i => q i - 1
      D := fun i => d (i+1)
      A := A
      r := r
      hr := hr
      zero := hA
      dp := fun i hi => hd (i+1) (by omega) (by omega)
      back := fun i hi => Nat.le_of_lt_succ (hp (i+1) (by omega) (by omega))
      mono := fun i j hij hj => hmono (i+1) (j+1) (by omega) (by omega)
      bound := fun i hi => by
        have := (hq i (Nat.lt_succ_of_le hi)).2.1
        omega
      dual := dual
      left := fun i hi => ha (i+1) (by omega) (by omega)
      right := fun i hi => by
        rw [Nat.sub_add_cancel (hq i (Nat.lt_succ_of_le hi)).1]
        exact hb i (Nat.lt_succ_of_le hi)
    }
    rw [Nat.cast_succ]
    exact SkiTable.final_gap s
