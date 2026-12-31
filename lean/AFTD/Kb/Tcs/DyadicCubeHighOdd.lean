import AFTD.Prelude

/-!
# dyadic_cube_high_odd

Topic: combinatorics   Node: 78668ae73114

Provenance: helper lemma. OP-1987, IN-3655. Projective three-cubes in arXiv:1810.01225, Conjecture 5.1, and arXiv:2611.23559, Proposition 2. Dyadic specialization of Proposition 2 with its odd-density split.

A three-cube-free subset of the cyclic group of order 2^n, n positive, has density at most five eighths if it occupies more than two thirds of the odd residues.
-/

namespace DyadLayer
open Finset

variable {n : ℕ}

theorem parity_add (hn : 1 ≤ n) (x y : ZMod (2^n)) :
    (x + y).val % 2 = (x.val + y.val) % 2 := by
  rw [ZMod.val_add, Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (show n ≠ 0 by omega))]

theorem parity_double (hn : 1 ≤ n) (x : ZMod (2^n)) : (x + x).val % 2 = 0 := by
  rw [parity_add hn]
  omega

theorem parity_shift (hn : 1 ≤ n) (x t : ZMod (2^n)) (ht : t.val % 2 = 0) :
    (x + t).val % 2 = x.val % 2 := by
  rw [parity_add hn]
  omega

theorem triple_injective (n : ℕ) :
    Function.Injective (fun x : ZMod (2^n) => x + x + x) := by
  have h3 : Nat.Coprime 3 (2^n) := (show Nat.Coprime 3 2 by decide).pow_right n
  have hu : IsUnit (3 : ZMod (2^n)) := by
    simpa using (ZMod.unitOfCoprime 3 h3).isUnit
  intro x y hxy
  apply hu.mul_right_injective
  change 3 * x = 3 * y
  rw [show 3 * x = x + x + x by ring, show 3 * y = y + y + y by ring]
  exact hxy

theorem card_split (A : Finset (ZMod (2^n))) :
    (A.filter fun x => x.val % 2 = 0).card + (A.filter fun x => x.val % 2 = 1).card =
      A.card := by
  have heq : (A.filter fun x => x.val % 2 = 1) =
      (A.filter fun x => ¬ x.val % 2 = 0) := by
    ext x
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [heq, card_filter_add_card_filter_not]

theorem card_odd (hn : 1 ≤ n) :
    2 * (univ.filter fun x : ZMod (2^n) => x.val % 2 = 1).card = 2^n := by
  have heq : (univ.filter fun x : ZMod (2^n) => x.val % 2 = 0).card =
      (univ.filter fun x : ZMod (2^n) => x.val % 2 = 1).card := by
    refine card_bijective (· + 1) (AddGroup.addRight_bijective _) fun x => ?_
    have h1 : 1 < 2^n := one_lt_pow₀ (by decide) (by omega)
    simp only [mem_filter, mem_univ, true_and, parity_add hn,
      ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1]
    omega
  have h := card_split (univ : Finset (ZMod (2^n)))
  rw [heq, card_univ, ZMod.card] at h
  omega

theorem card_even (hn : 1 ≤ n) :
    2 * (univ.filter fun x : ZMod (2^n) => x.val % 2 = 0).card = 2^n := by
  have h := card_split (univ : Finset (ZMod (2^n)))
  rw [card_univ, ZMod.card] at h
  have := card_odd hn
  omega

theorem exists_half (x : ZMod (2^n)) (hx : x.val % 2 = 0) :
    ∃ t : ZMod (2^n), t + t = x := by
  refine ⟨↑(x.val / 2), ?_⟩
  rw [← Nat.cast_add, show x.val / 2 + x.val / 2 = x.val by omega, ZMod.natCast_zmod_val]

theorem card_double (hn : 1 ≤ n) (A : Finset (ZMod (2^n))) :
    (univ.filter fun x : ZMod (2^n) => x + x ∈ A).card =
      2 * (A.filter fun x => x.val % 2 = 0).card := by
  let k := (univ.filter fun x : ZMod (2^n) => x + x = 0).card
  have hd (S : Finset (ZMod (2^n))) :
      (univ.filter fun x : ZMod (2^n) => x + x ∈ S).card =
        (S.filter fun x => x.val % 2 = 0).card * k := by
    have hf : (univ.filter fun x : ZMod (2^n) => x + x ∈ S) =
        (univ.filter fun x : ZMod (2^n) => x + x ∈ S.filter fun y => y.val % 2 = 0) := by
      ext x
      simp [parity_double hn]
    rw [hf, ← sum_card_fiberwise_eq_card_filter _ _ (fun x => x + x)]
    refine sum_const_nat fun y hy => ?_
    obtain ⟨t, rfl⟩ := exists_half y (mem_filter.mp hy).2
    symm
    refine card_bijective (· + t) (AddGroup.addRight_bijective _) fun x => ?_
    simp only [mem_filter, mem_univ, true_and, add_add_add_comm x t x t, add_eq_right]
  have hc := hd univ
  simp only [mem_univ, filter_true, card_univ, ZMod.card] at hc
  have he := card_even hn
  have hk : k = 2 := by
    have hp : 0 < 2^n := by positivity
    apply Nat.eq_of_mul_eq_mul_left (show 0 <
      (univ.filter fun x : ZMod (2^n) => x.val % 2 = 0).card by omega)
    rw [← hc, mul_comm, he]
  rw [hd, hk, mul_comm]

theorem sum_shift (hn : 1 ≤ n) (p : ℕ) (f : ZMod (2^n) → ℕ)
    (t : ZMod (2^n)) (ht : t.val % 2 = 0) :
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = p), f (x + t)) =
      ∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = p), f x := by
  refine sum_bijective (· + t) (AddGroup.addRight_bijective _) (fun x => ?_) (fun _ _ => rfl)
  simp only [mem_filter, parity_shift hn x t ht, mem_univ]

theorem sum_triple (hn : 1 ≤ n) (p : ℕ) (f : ZMod (2^n) → ℕ) :
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = p), f (x + x + x)) =
      ∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = p), f x := by
  refine sum_bijective _ (Finite.injective_iff_bijective.mp (triple_injective n))
    (fun x => ?_) (fun _ _ => rfl)
  simp only [mem_filter, mem_univ, true_and, add_comm (x + x) x,
    parity_shift hn x _ (parity_double hn x)]

theorem sum_mem (A : Finset (ZMod (2^n))) (p : ℕ) :
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = p),
      if x ∈ A then 1 else 0) = (A.filter fun x => x.val % 2 = p).card := by
  rw [← card_filter]
  congr 1
  ext x
  simp [and_comm]

theorem sum_double_mem (hn : 1 ≤ n) (A : Finset (ZMod (2^n))) :
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = 0),
      if x + x ∈ A then 1 else 0) +
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = 1),
      if x + x ∈ A then 1 else 0) = 2 * (A.filter fun x => x.val % 2 = 0).card := by
  rw [← card_double hn, ← card_filter, ← card_filter,
    ← card_split (univ.filter fun x : ZMod (2^n) => x + x ∈ A)]
  simp only [filter_filter, and_comm]

theorem odd_cube_ineq (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2 ^ n), x ∈ A → y ∈ A → z ∈ A → x + y ∈ A →
      x + z ∈ A → y + z ∈ A → x + y + z ∉ A) :
    2 * (A.filter fun x => x.val % 2 = 1).card +
    (∑ x ∈ univ.filter (fun x : ZMod (2^n) => x.val % 2 = 1),
      if x + x ∈ A then 1 else 0) ≤ 2^n := by
  let f (x : ZMod (2^n)) : ℕ := if x ∈ A then 1 else 0
  let X := univ.filter (fun x : ZMod (2^n) => x.val % 2 = 1)
  have hc : (∑ x ∈ X, (f x + f (x+x+x) + f (x+x))) ≤ ∑ _x ∈ X, 2 := by
    refine sum_le_sum fun x _ => ?_
    simp only [f]
    split_ifs with hx h3 h2 <;> try decide
    exact (h x x x hx hx hx h2 h2 h2 h3).elim
  rw [sum_add_distrib, sum_add_distrib, sum_triple hn 1 f,
    sum_const, smul_eq_mul, mul_comm, card_odd hn] at hc
  rw [two_mul, ← sum_mem]
  exact hc

theorem even_repeat_forbidden (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2 ^ n), x ∈ A → y ∈ A → z ∈ A → x + y ∈ A →
      x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (hb : 2^n < 3 * (A.filter fun x => x.val % 2 = 1).card)
    (x : ZMod (2^n)) (hx : x.val % 2 = 0) (ha : x ∈ A) : x + x ∉ A := by
  intro haa
  let f (z : ZMod (2^n)) : ℕ := if z ∈ A then 1 else 0
  let X := univ.filter (fun z : ZMod (2^n) => z.val % 2 = 1)
  have hc : (∑ z ∈ X, (f z + f (z+x) + f (z+(x+x)))) ≤ ∑ _z ∈ X, 2 := by
    refine sum_le_sum fun z _ => ?_
    simp only [f]
    split_ifs with hz hzx hzz <;> try decide
    rw [← add_assoc] at hzz
    exact (h z x x hz ha ha hzx hzx haa hzz).elim
  rw [sum_add_distrib, sum_add_distrib, sum_shift hn 1 f x hx,
    sum_shift hn 1 f (x+x) (parity_double hn x), sum_const, smul_eq_mul, mul_comm, card_odd hn] at hc
  rw [← sum_mem] at hb
  dsimp only [X, f] at hc
  omega

theorem even_sum_forbidden (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2 ^ n), x ∈ A → y ∈ A → z ∈ A → x + y ∈ A →
      x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (hb : 3 * 2^n < 8 * (A.filter fun x => x.val % 2 = 1).card)
    (x y : ZMod (2^n)) (hx : x.val % 2 = 0) (hy : y.val % 2 = 0)
    (ha : x ∈ A) (hb' : y ∈ A) : x + y ∉ A := by
  intro haa
  let f (z : ZMod (2^n)) : ℕ := if z ∈ A then 1 else 0
  let X := univ.filter (fun z : ZMod (2^n) => z.val % 2 = 1)
  have hc : (∑ z ∈ X, (f z + f (z+x) + f (z+y) + f (z+(x+y)))) ≤ ∑ _z ∈ X, 3 := by
    refine sum_le_sum fun z _ => ?_
    simp only [f]
    split_ifs with hz hzx hzy hzxy <;> try decide
    rw [← add_assoc] at hzxy
    exact (h z x y hz ha hb' hzx hzy haa hzxy).elim
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib,
    sum_shift hn 1 f x hx, sum_shift hn 1 f y hy,
    sum_shift hn 1 f (x+y) ((parity_shift hn x y hy).trans hx), sum_const, smul_eq_mul] at hc
  rw [← sum_mem] at hb
  have ho := card_odd hn
  dsimp only [X, f] at hc
  omega

end DyadLayer

open DyadLayer

theorem dyadic_cube_high_odd (n : ℕ) (hn : 1 ≤ n) (A : Finset (ZMod (2^n)))
    (h : ∀ x y z : ZMod (2 ^ n), x ∈ A → y ∈ A → z ∈ A → x + y ∈ A →
      x + z ∈ A → y + z ∈ A → x + y + z ∉ A)
    (hb : 2^n < 3 * (A.filter fun x => x.val % 2 = 1).card) :
    8 * A.card ≤ 5 * 2^n := by
  let Q := Finset.univ.filter (fun x : ZMod (2^n) => x.val % 2 = 0)
  let g (x : ZMod (2^n)) : ℕ := if x + x ∈ A then 1 else 0
  have he : 2 * Q.card = 2^n := card_even hn
  have hs := card_split A
  have hd := sum_double_mem hn A
  change (∑ x ∈ Q, g x) + _ = _ at hd
  have ho := odd_cube_ineq hn A h
  by_cases hb' : 3 * 2^n < 8 * (A.filter fun x => x.val % 2 = 1).card
  · have hu : 2 * (∑ x ∈ Q, g x) ≤ Q.card := by
      by_cases ht : ∃ t ∈ Q, t + t ∈ A
      · obtain ⟨t, ht, ha⟩ := ht
        have ht0 := (Finset.mem_filter.mp ht).2
        have hc : (∑ x ∈ Q, (g x + g (x+t))) ≤ ∑ _x ∈ Q, 1 := by
          refine Finset.sum_le_sum fun x _ => ?_
          simp only [g, add_add_add_comm x t x t]
          split_ifs with hx hxt <;> try decide
          exact (even_sum_forbidden hn A h hb' (x+x) (t+t)
            (parity_double hn x) (parity_double hn t) hx ha hxt).elim
        rw [Finset.sum_add_distrib, sum_shift hn 0 g t ht0] at hc
        simpa only [two_mul, Finset.sum_const, smul_eq_mul, mul_one] using hc
      · push Not at ht
        have hzero : (∑ x ∈ Q, g x) = 0 :=
          Finset.sum_eq_zero fun x hx => if_neg (ht x hx)
        rw [hzero]
        omega
    omega
  · let f (x : ZMod (2^n)) : ℕ := if x ∈ A then 1 else 0
    have hc : (∑ x ∈ Q, (f x + g x)) ≤ ∑ _x ∈ Q, 1 := by
      refine Finset.sum_le_sum fun x hx => ?_
      simp only [f, g]
      split_ifs with ha haa <;> try decide
      exact (even_repeat_forbidden hn A h hb x (Finset.mem_filter.mp hx).2 ha haa).elim
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at hc
    have hf : (∑ x ∈ Q, f x) = (A.filter fun x => x.val % 2 = 0).card := sum_mem A 0
    omega
