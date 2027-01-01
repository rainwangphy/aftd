import AFTD.Prelude
import AFTD.Kb.Tcs.OddLabelAnchors

/-!
# odd_prime_anchor_row_load

Topic: graphs   Node: 0c212fd2e49c

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

Take a finite set Q of odd primes r with 3r < 2n all assigned the same positive anchor q by a. Take natural sizes k(r). Assume that for j < k(r) the odd cofactor 2j+1 is smaller than every member of Q and its product with r is below 2n. If a permutation e meets all odd_label_anchors a i at e(i)+1, the sum of k(r) over Q is at most floor(n/q).
-/

theorem odd_prime_anchor_row_load {n q : ℕ} (a k : ℕ → ℕ) (Q : Finset ℕ)
    (hq : 0 < q)
    (base : ∀ r ∈ Q, r.Prime ∧ r ≠ 2 ∧ 3*r < 2*n ∧ a r = q)
    (small : ∀ r ∈ Q, ∀ j < k r, r*(2*j+1) < 2*n ∧ ∀ s ∈ Q, 2*j+1 < s)
    (e : Equiv.Perm (Fin n)) (he : ∀ i, odd_label_anchors a i ⊆ ((e i).val+1).primeFactors) :
    (∑ r ∈ Q, k r) ≤ n/q := by
  classical
  let P := Q.sigma fun r => Finset.range (k r)
  let v (u : Σ _r : ℕ, ℕ) := u.1*(2*u.2+1)
  have prop (u : Σ _r : ℕ, ℕ) (hu : u ∈ P) :
      u.1 ∈ Q ∧ v u < 2*n ∧ Odd (v u) ∧ ∀ s ∈ Q, 2*u.2+1 < s := by
    obtain ⟨hr,hj⟩ := Finset.mem_sigma.mp hu
    obtain ⟨hsmall,hs⟩ := small _ hr _ (Finset.mem_range.mp hj)
    have hr' := (base _ hr).1
    have hn : u.1 ≠ 2 := (base _ hr).2.1
    exact ⟨hr,hsmall,(hr'.odd_of_ne_two hn).mul ⟨u.2,rfl⟩,hs⟩
  let idx (u : P) : Fin n := ⟨v u.val / 2,by have h := (prop _ u.property).2.1; omega⟩
  have val (u : P) : 2*(idx u).val+1 = v u.val := by
    obtain ⟨t,ht⟩ := (prop _ u.property).2.2.1
    dsimp only [idx]
    omega
  have inj : Function.Injective idx := by
    intro u w heq
    have he' : v u.val = v w.val := by rw [← val u, ← val w, heq]
    have hu := (base _ (prop _ u.property).1).1
    have hw := (base _ (prop _ w.property).1).1
    have hd : u.val.1 ∣ v w.val := by rw [← he']; exact dvd_mul_right _ _
    have eq : u.val.1 = w.val.1 := by
      rcases hu.dvd_mul.mp hd with h | h
      · exact (Nat.prime_dvd_prime_iff_eq hu hw).mp h
      have := Nat.le_of_dvd (show 0 < 2*w.val.2+1 by omega) h
      have := (prop _ w.property).2.2.2 _ (prop _ u.property).1
      omega
    dsimp [v] at he'
    rw [eq] at he'
    have h := Nat.eq_of_mul_eq_mul_left hw.pos he'
    apply Subtype.ext
    exact Sigma.ext eq (heq_of_eq (by omega))
  have div (u : P) : q ∣ (e (idx u)).val+1 := by
    obtain ⟨hr, _, hlt, ha⟩ := base _ (prop _ u.property).1
    apply Nat.dvd_of_mem_primeFactors
    apply he
    apply Finset.mem_image.mpr
    refine ⟨_, Finset.mem_filter.mpr ⟨?_,hlt⟩, ha⟩
    rw [val]
    exact hr.mem_primeFactors (dvd_mul_right _ _) (Nat.mul_pos hr.pos (by omega)).ne'
  let f (u : P) := (e (idx u)).val+1
  let g (u : P) : Fin (n/q) := ⟨f u / q - 1, by
    have hle : f u / q ≤ n/q := Nat.div_le_div_right (show f u ≤ n by dsimp [f]; omega)
    have hp : 0 < f u / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (div u)) hq
    omega⟩
  have hi : Function.Injective g := by
    intro u w heq
    have hu : 0 < f u / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (div u)) hq
    have hw : 0 < f w / q := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (div w)) hq
    have hh := congrArg Fin.val heq
    change f u / q - 1 = f w / q - 1 at hh
    have he : f u / q = f w / q := by omega
    have ht := congrArg (fun a => a*q) he
    change f u / q * q = f w / q * q at ht
    rw [Nat.div_mul_cancel (show q ∣ f u from div u),
      Nat.div_mul_cancel (show q ∣ f w from div w)] at ht
    exact inj (e.injective (Fin.ext (Nat.succ.inj ht)))
  have hc := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_fin] at hc
  simpa only [P,Finset.card_sigma,Finset.card_range] using hc
