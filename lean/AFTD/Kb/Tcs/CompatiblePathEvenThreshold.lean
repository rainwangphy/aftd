import AFTD.Prelude
import AFTD.Kb.Tcs.CompatibleEvenFamilyLift
import AFTD.Kb.Tcs.TwoBlockPathFamily
import AFTD.Kb.Tcs.MaxCompatiblePermSetCard
import AFTD.Kb.Tcs.PathAdjMatrix

/-!
# compatible_path_even_threshold

Topic: combinatorics   Node: 965b67b7991e

Provenance: helper lemma. OP-4854, IN-3777. Uniform construction for OP-4854 extending the fixed-size lower bounds in arXiv:2611.40762 Table 1 and Corollary 5.3. Experiment 98163 tested the endpoint and split criteria.

Let L,n be natural numbers. Put P=(2L+2)! and D=4 times the product of 1+Pk over 0≤k≤2L. For each even n at least 2PD+2, the maximum sizes of compatible families in dimensions n and n+1 are both at least L.
-/

namespace CP

open Finset

private lemma tune {P D n : ℕ} (hP : 0 < P) (he : Even n)
    (cop : ∀ p : ℕ, Nat.Prime p → p ∣ P → p ≠ 2 → Nat.Coprime D p) :
    ∃ u : ℕ, 0 < u ∧ u ≤ 2 * P ∧
      ∀ p : ℕ, Nat.Prime p → p ∣ P →
        D * u ≡ (if p ∣ n + 1 then 1 else 0) [MOD p] := by
  have loc : ∀ p : ℕ, ∃ v : ℕ, p ∈ P.primeFactors →
      D * v ≡ (if p ∣ n + 1 then 1 else 0) [MOD p] := by
    intro p
    by_cases hm : p ∈ P.primeFactors
    · by_cases h : p ∣ n + 1
      · have ne : p ≠ 2 := by
          have hn := he.two_dvd
          intro e
          subst p
          omega
        have c := cop p (Nat.prime_of_mem_primeFactors hm)
          (Nat.dvd_of_mem_primeFactors hm) ne
        obtain ⟨z, hz, hz'⟩ := Nat.chineseRemainder c 0 1
        obtain ⟨v, ev⟩ := Nat.modEq_zero_iff_dvd.mp hz
        refine ⟨v, fun _ => ?_⟩
        rw [if_pos h, ← ev]
        exact hz'
      exact ⟨0, fun _ => by rw [if_neg h, mul_zero]⟩
    exact ⟨0, fun hp => (hm hp).elim⟩
  choose f hf using loc
  obtain ⟨v, hv⟩ := Nat.chineseRemainderOfFinset f (fun p => p) P.primeFactors
    (fun _ hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
    (by
      intro p hp q hq ne
      exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr ne)
  have lt := Nat.mod_lt v hP
  refine ⟨v % P + P, by omega, by omega, ?_⟩
  intro p hp hd
  have mem := Nat.mem_primeFactors.mpr ⟨hp, hd, hP.ne'⟩
  have ev : v % P + P ≡ v [MOD P] :=
    Nat.add_modEq_right.trans (Nat.mod_modEq v P)
  exact (((ev.of_dvd hd).trans (hv p mem)).mul_left D).trans (hf p mem)

private lemma split_sizes {P D n : ℕ} (hP : 0 < P) (hD : 0 < D) (evenD : 2 ∣ D)
    (cop : ∀ p : ℕ, Nat.Prime p → p ∣ P → p ≠ 2 → Nat.Coprime D p)
    (big : D * (2 * P) + 2 ≤ n) (he : Even n) :
    ∃ q r : ℕ, 3 ≤ q ∧ 3 ≤ r ∧ Odd q ∧ Odd r ∧ n = (q-1)+(r-1) ∧
      Nat.Coprime P q ∧ Nat.Coprime P r ∧ D ∣ q-1 := by
  obtain ⟨u, hu, ub, spec⟩ := tune hP he cop
  let x := D * u
  have xn : x + 2 ≤ n := (Nat.add_le_add_right (Nat.mul_le_mul_left D ub) 2).trans big
  have xp : 0 < x := Nat.mul_pos hD hu
  have xe : 2 ∣ x := evenD.mul_right u
  have en := he.two_dvd
  have avoid (p : ℕ) (hp : Nat.Prime p) (hd : p ∣ P) :
      ¬p ∣ x + 1 ∧ ¬p ∣ n + 1 - x := by
    have hm : x ≡ (if p ∣ n + 1 then 1 else 0) [MOD p] := spec p hp hd
    by_cases h : p ∣ n + 1
    · rw [if_pos h] at hm
      constructor
      · intro hq
        have h2 : p ∣ 2 := ((hm.add_right 1).dvd_iff (dvd_refl p)).mp hq
        have e : p = 2 := (Nat.dvd_prime_two_le Nat.prime_two hp.two_le).mp h2
        subst p
        omega
      · intro hr
        have hx : p ∣ x := by
          have hh := Nat.dvd_sub h hr
          rwa [show n + 1 - (n + 1 - x) = x by omega] at hh
        exact hp.not_dvd_one ((hm.dvd_iff (dvd_refl p)).mp hx)
    rw [if_neg h] at hm
    constructor
    · intro hq
      exact hp.not_dvd_one (((hm.add_right 1).dvd_iff (dvd_refl p)).mp hq)
    · intro hr
      have hh := dvd_add (Nat.modEq_zero_iff_dvd.mp hm) hr
      rw [show x + (n + 1 - x) = n + 1 by omega] at hh
      exact h hh
  refine ⟨x + 1, n + 1 - x, by omega, by omega, Nat.odd_iff.mpr (by omega),
    Nat.odd_iff.mpr (by omega), by omega, ?_, ?_, ?_⟩
  · by_contra bad
    obtain ⟨p, hp, hd, hq⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (avoid p hp hd).1 hq
  · by_contra bad
    obtain ⟨p, hp, hd, hr⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    exact (avoid p hp hd).2 hr
  · rw [Nat.add_sub_cancel]
    exact dvd_mul_right D u

theorem arith (L n : ℕ)
    (hn : let P := Nat.factorial (2 * L + 2)
          let D := 4 * ∏ k ∈ Finset.range (2 * L + 1), (1 + P * k)
          D * (2 * P) + 2 ≤ n) (he : Even n) :
    ∃ q r : ℕ, 3 ≤ q ∧ 3 ≤ r ∧ Odd q ∧ Odd r ∧ n = (q-1)+(r-1) ∧
      (∃ a : Fin L → ℕ, (∀ i, Nat.Coprime (a i) q) ∧
        ∀ i j, i < j → Nat.Coprime (a i + a j) q ∧ Nat.Coprime (a j - a i) q ∧
          2 * (a i + a j) ∣ q-1 ∧ 0 < a i ∧ 0 < a j) ∧
      (∃ a : Fin L → ℕ, (∀ i, Nat.Coprime (a i) r) ∧
        ∀ i j, i < j → Nat.Coprime (a i + a j) r ∧ Nat.Coprime (a j - a i) r ∧
          0 < a i ∧ 0 < a j) := by
  let P := Nat.factorial (2 * L + 2)
  let f : ℕ → ℕ := fun k => 1 + P * k
  let D := 4 * ∏ k ∈ range (2 * L + 1), f k
  have hP : 0 < P := Nat.factorial_pos _
  have hD : 0 < D := by
    refine Nat.mul_pos (by decide : 0 < 4) (Finset.prod_pos ?_)
    intro k _
    exact Nat.add_pos_left (by decide : 0 < 1) _
  have evenD : 2 ∣ D := dvd_trans (by decide : 2 ∣ (4 : ℕ)) (dvd_mul_right _ _)
  have cop : ∀ p : ℕ, Nat.Prime p → p ∣ P → p ≠ 2 → Nat.Coprime D p := by
    intro p hp hd ne
    have h2 := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm ne)
    have h4 : Nat.Coprime 4 p := h2.mul_left h2
    refine h4.mul_left (Nat.coprime_prod_left_iff.mpr ?_)
    intro k _
    exact (Nat.add_coprime_iff_left (hd.mul_right k)).mpr (Nat.coprime_one_left p)
  change D * (2 * P) + 2 ≤ n at hn
  obtain ⟨q, r, hq, hr, oq, orr, sum, pq, pr, dq⟩ :=
    split_sizes hP hD evenD cop hn he
  have small (k : ℕ) (hk : 0 < k) (kl : k ≤ 2 * L + 2) : k ∣ P :=
    Nat.dvd_factorial hk kl
  have divD (k : ℕ) (hk : k ≤ 2 * L) : 4 * f k ∣ D :=
    Nat.mul_dvd_mul_left 4 (Finset.dvd_prod_of_mem f (mem_range.mpr (by omega)))
  have unitQ (k : ℕ) (hk : k ∣ D) : Nat.Coprime k q := by
    have h : Nat.Coprime (q - 1) q :=
      (Nat.coprime_self_sub_left (by omega : 1 ≤ q)).mpr (Nat.coprime_one_left q)
    exact h.of_dvd_left (dvd_trans hk dq)
  refine ⟨q, r, hq, hr, oq, orr, sum, ?_, ?_⟩
  · let a : Fin L → ℕ := fun i => f (2 * i.val)
    have ap (i : Fin L) : 0 < a i := Nat.add_pos_left (by decide : 0 < 1) _
    refine ⟨a, ?_, ?_⟩
    · intro i
      exact unitQ _ (dvd_trans (dvd_mul_left _ 4) (divD (2 * i.val) (by omega)))
    intro i j ij
    have twice : 2 * (a i + a j) ∣ D := by
      have e : 2 * (a i + a j) = 4 * f (i.val + j.val) := by
        dsimp only [a, f]
        ring
      rw [e]
      exact divD _ (by omega)
    refine ⟨unitQ _ (dvd_trans (dvd_mul_left _ 2) twice), ?_, dvd_trans twice dq,
      ap i, ap j⟩
    have cd := pq.of_dvd_left (small (j.val - i.val) (by omega) (by omega))
    have e : a j - a i = P * (2 * (j.val - i.val)) := by
      dsimp only [a, f]
      rw [Nat.add_sub_add_left, ← Nat.mul_sub, ← Nat.mul_sub]
    rw [e]
    exact pq.mul_left (oq.coprime_two_left.mul_left cd)
  · refine ⟨fun i => i.val + 1, ?_, ?_⟩
    · intro i
      exact pr.of_dvd_left (small (i.val+1) (by omega) (by omega))
    intro i j ij
    exact ⟨pr.of_dvd_left (small (i.val+1+(j.val+1)) (by omega) (by omega)),
      pr.of_dvd_left (small ((j.val+1)-(i.val+1)) (by omega) (by omega)), Nat.succ_pos _, Nat.succ_pos _⟩

end CP

theorem compatible_path_even_threshold (L n : ℕ)
    (hn : let P := Nat.factorial (2 * L + 2)
          let D := 4 * ∏ k ∈ Finset.range (2 * L + 1), (1 + P * k)
          D * (2 * P) + 2 ≤ n) (he : Even n) :
    L ≤ max_compatible_perm_set_card n ∧ L ≤ max_compatible_perm_set_card (n+1) := by
  obtain ⟨q, r, hq, hr, oq, orr, split, ⟨a, ha, qa⟩, ⟨b, hb, rb⟩⟩ := CP.arith L n hn he
  obtain ⟨f, hf⟩ := two_block_path_family hq hr oq orr split a b ha hb
    (fun i j lt => ⟨(qa i j lt).1, (qa i j lt).2.1, (qa i j lt).2.2.1⟩)
    (fun i j lt => ⟨(rb i j lt).1, (rb i j lt).2.1⟩)
  exact compatible_even_family_lift (by omega) he f hf
