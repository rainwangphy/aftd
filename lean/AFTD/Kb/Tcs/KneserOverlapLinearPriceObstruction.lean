import AFTD.Prelude
import AFTD.Kb.Tcs.KneserBipartiteMissCount

/-!
# kneser_overlap_linear_price_obstruction

Topic: combinatorics   Node: aa5f05c1d6d1

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Experiment 94610. Obstruction to using the two shifted weighted maxima independently with a common price per vertex.

In the k=5, n=12 pricing model take two disjoint triples with one marked position each. Encode each triple by i=3b+j with b the mark bit and j the other count. For a pair of such indices w counts the completions, f the number of present marks, and g the number of triples with strict majority. The sum of w times max(2−f−g,0) is 502. For any real prices p between zero and w, the larger of the two weighted tests summing w−p+p f or w−p+p g exceeds C(12,5)−H_a for every a<5.
-/

open Finset in
theorem kneser_overlap_linear_price_obstruction :
    let D := range 6 ×ˢ range 6
    let b (i : ℕ) : ℕ := if 3 ≤ i then 1 else 0
    let c (i : ℕ) := b i + i%3
    let u (i : ℕ) : ℕ := if 2 ≤ c i then 1 else 0
    let f (x : ℕ × ℕ) := b x.1 + b x.2
    let g (x : ℕ × ℕ) := u x.1 + u x.2
    let w (x : ℕ × ℕ) := if c x.1 + c x.2 ≤ 5 then
      Nat.choose 2 (x.1%3) * Nat.choose 2 (x.2%3) *
        Nat.choose 6 (5-(c x.1+c x.2)) else 0
    (∑ x ∈ D, w x * (2 - (f x + g x))) = 502 ∧
    ∀ p : ℕ × ℕ → ℝ, (∀ x ∈ D, 0 ≤ p x ∧ p x ≤ w x) →
      let val (t : ℕ × ℕ → ℕ) := ∑ x ∈ D, ((w x : ℝ) - p x + p x * t x)
      ∀ a < 5, (Nat.choose 12 5 : ℝ) <
        max (val f) (val g) + kneser_bipartite_miss_count 5 2 a := by
  intro D b c u f g w
  have sum : (∑ x ∈ D, w x * (2 - (f x + g x))) = 502 := by
    unfold D w f g u c b
    decide +kernel
  have total : (∑ x ∈ D, w x) = Nat.choose 12 5 := by
    unfold D w c b
    decide +kernel
  refine ⟨sum,?_⟩
  intro p hp val a ha
  have ge : 252 ≤ kneser_bipartite_miss_count 5 2 a := by
    interval_cases a <;> decide +kernel
  have bound (W F G : ℕ) (P : ℝ) (lo : 0 ≤ P) (hi : P ≤ W) :
      2 * (W : ℝ) - (W : ℝ) * ((2 - (F + G) : ℕ) : ℝ) ≤
        ((W : ℝ) - P + P * F) + ((W : ℝ) - P + P * G) := by
    by_cases h : F + G ≤ 2
    · rw [Nat.cast_sub h,Nat.cast_add]
      push_cast
      have h' : (F : ℝ) + G ≤ 2 := by exact_mod_cast h
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr h')]
    rw [Nat.sub_eq_zero_of_le (not_le.mp h).le,Nat.cast_zero]
    have h' : 2 ≤ (F : ℝ) + G := by exact_mod_cast (not_le.mp h).le
    linarith only [mul_nonneg lo (sub_nonneg.mpr h')]
  have v := sum_le_sum (s := D) (fun x hx => bound (w x) (f x) (g x) (p x) (hp x hx).1 (hp x hx).2)
  rw [sum_sub_distrib,← mul_sum,sum_add_distrib] at v
  have m : (∑ x ∈ D, (w x : ℝ)) = (Nat.choose 12 5 : ℝ) := by exact_mod_cast total
  have z : (∑ x ∈ D, (w x : ℝ) * ((2 - (f x + g x) : ℕ) : ℝ)) = 502 := by exact_mod_cast sum
  rw [m,z] at v
  change 2 * (Nat.choose 12 5 : ℝ) - 502 ≤ val f + val g at v
  have ge' : (252 : ℝ) ≤ kneser_bipartite_miss_count 5 2 a := by exact_mod_cast ge
  linarith only [v,ge',le_max_left (val f) (val g),le_max_right (val f) (val g)]
