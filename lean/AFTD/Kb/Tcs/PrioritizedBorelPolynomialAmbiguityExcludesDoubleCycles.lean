import AFTD.Prelude
import AFTD.Kb.Tcs.PrioritizedBorelDoubleCycleAmplification
import AFTD.Kb.Tcs.Op1385StateWalk

/-!
# prioritized_borel_polynomial_ambiguity_excludes_double_cycles

Topic: automata   Node: e7175914d068

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

If the number of state walks between any pair of fixed endpoints spelling a given word is polynomially bounded in its length, no two distinct closed walks from the same state spell the same word.
-/

set_option maxHeartbeats 900000

private theorem op1385_polynomial_below_two_pow (C d L : ℕ) : ∃ n, C * (n*L+1)^d < 2^n := by
  let A := C*(L+1)^d+1
  have hA : 0 < (A : ℝ) := by dsimp [A]; positivity
  have ht := tendsto_pow_const_div_const_pow_of_one_lt d (r := (2 : ℝ)) (by norm_num)
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ)^d / (2 : ℝ)^n < 1/(A : ℝ) :=
    ht.eventually_lt_const (by positivity)
  obtain ⟨n,h,hp⟩ := (hev.and (Filter.eventually_ge_atTop 1)).exists
  have he : A*n^d < 2^n := by
    have hh := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^n) hA).mp h
    rw [one_mul, mul_comm] at hh
    exact_mod_cast hh
  refine ⟨n,lt_of_le_of_lt ?_ he⟩
  have hn : n*L+1 ≤ n*(L+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
  calc
    C * (n*L+1)^d ≤ C * (n*(L+1))^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _)
    _ = (C*(L+1)^d)*n^d := by rw [mul_pow]; ring
    _ ≤ A*n^d := Nat.mul_le_mul_right _ (by dsimp [A]; omega)

theorem prioritized_borel_polynomial_ambiguity_excludes_double_cycles {Q : Type} [Fintype Q]
    (T : Q → Bool → Q → Prop) (C d : ℕ)
    (hpoly : ∀ p q (w : List Bool), Set.ncard {xs : List (Bool × Q) |
      Op1385StateWalk T p xs q ∧ xs.map Prod.fst = w} ≤ C * (w.length+1)^d) :
    ∀ q x y, Op1385StateWalk T q x q → Op1385StateWalk T q y q →
      x.map Prod.fst = y.map Prod.fst → x = y := by
  classical
  intro q x y hx hy hw
  by_contra he
  obtain ⟨n,hn⟩ := op1385_polynomial_below_two_pow C d x.length
  obtain ⟨w,F,hlen,hF,hmem⟩ := prioritized_borel_double_cycle_amplification T q x y hx hy hw he n
  let S := {xs : List (Bool × Q) | Op1385StateWalk T q xs q ∧ xs.map Prod.fst = w}
  have hfin : S.Finite := (List.finite_length_eq (Bool × Q) w.length).subset (by
    intro xs h
    exact (List.length_map ..).symm.trans (congrArg List.length h.2))
  have hle : F.card ≤ S.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun z hz => hmem z hz) hfin
  have hb := hle.trans (hpoly q q w)
  rw [hlen,hF] at hb
  omega
