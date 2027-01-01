import AFTD.Prelude
import AFTD.Kb.Tcs.FinitePrimeWeightedCut
import AFTD.Kb.Tcs.OddPrimeMomentWeight

/-!
# odd_prime_cut_moment

Topic: graphs   Node: 59cde1c0681f

Provenance: helper lemma. Helper for OP-4714, arXiv:2208.08488 Conjecture 25. Two-generator counts for the small-prime step of the divisibility construction.

Let a map a finite set S of primes to primes, with the reciprocal sum in every group p strictly below 1/p. Let P be a nonempty set of targets with product u. If every member of a nonempty finite set Y of odd positive integers has a divisor in every group of P, then ∑Y > u|Y|².
-/

theorem odd_prime_cut_moment (Y : Finset ℕ) (hy : ∀ y ∈ Y, Odd y)
    (S : Finset ℕ) (a : ℕ → ℕ) (pr : ∀ r ∈ S, r.Prime ∧ (a r).Prime)
    (cap : ∀ p ∈ S.image a, (∑ r ∈ S.filter (fun r => a r = p), 1/(r:ℝ)) < 1/(p:ℝ))
    (P : Finset ℕ) (hp : P ⊆ S.image a) (ne : P.Nonempty)
    (sat : ∀ y ∈ Y, ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ y) (ny : Y.Nonempty) :
    (∏ p ∈ P, p)*Y.card^2 < ∑ y ∈ Y, y := by
  classical
  let u := ∏ p ∈ P, (p:ℝ)
  let A := u*Y.card
  let μ := fun y : ℕ => max (2*A-(y:ℝ)) 0
  let b := fun d : ℕ => A^2/(d:ℝ)
  let w := fun r : ℕ => 1/(r:ℝ)
  let c := fun p : ℕ => ∑ r ∈ S.filter (fun r => a r = p), w r
  have hu : 0 < u := by
    apply Finset.prod_pos
    intro p h
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp (hp h)
    exact_mod_cast (pr r hr).2.pos
  have hA : 0 < A := mul_pos hu (by exact_mod_cast Finset.card_pos.mpr ny)
  have hc (p : ℕ) (h : p ∈ S.image a) : 0 < c p := by
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp h
    refine Finset.sum_pos ?_ ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
    intro t ht
    have ht' : 0 < t := (pr t (Finset.mem_filter.mp ht).1).1.pos
    unfold w
    positivity
  have small : (∏ p ∈ P, c p) < 1/u := by
    have hs : (∏ p ∈ P, c p) < ∏ p ∈ P, 1/(p:ℝ) :=
      Finset.prod_lt_prod_of_nonempty (fun p h => hc p (hp h))
        (fun p h => cap p (hp h)) ne
    rw [Finset.prod_div_distrib,Finset.prod_const_one] at hs
    exact hs
  have step (d : ℕ) (_ : 0 < d) (r : ℕ) (_ : r ∈ S) : b (d*r) ≤ b d * w r := by
    unfold b w
    rw [Nat.cast_mul,div_mul_eq_div_div]
    exact le_of_eq (by ring)
  have bound := finite_prime_weighted_cut Y id μ S a b w c
    (fun _ _ => le_max_right _ _) (fun r hr => (pr r hr).1) (fun p h => (hc p h).le)
    (fun d _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) step
    (odd_prime_moment_weight Y hy A) (fun _ _ => le_rfl) P hp
  have eq : Y.filter (fun y => ∀ p ∈ P, ∃ r ∈ S, a r = p ∧ r ∣ id y) = Y :=
    Finset.filter_eq_self.mpr sat
  rw [eq] at bound
  have total : (∑ y ∈ Y, (2*A-(y:ℝ))) < u*(Y.card:ℝ)^2 := by
    calc
      _ ≤ ∑ y ∈ Y, μ y := Finset.sum_le_sum fun _ _ => le_max_left _ _
      _ ≤ b 1 * ∏ p ∈ P, c p := bound
      _ < b 1 * (1/u) := mul_lt_mul_of_pos_left small
        (by unfold b; rw [Nat.cast_one,div_one]; exact sq_pos_of_pos hA)
      _ = _ := by
        unfold b A
        rw [Nat.cast_one,div_one]
        field_simp
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at total
  unfold A at total
  have result : u*(Y.card:ℝ)^2 < ∑ y ∈ Y, (y:ℝ) := by linarith only [total]
  unfold u at result
  rw [← Nat.cast_lt (α:=ℝ)]
  push_cast
  exact result
