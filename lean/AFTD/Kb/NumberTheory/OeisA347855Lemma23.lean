import AFTD.Prelude
import AFTD.Kb.NumberTheory.OeisA347855ResidueCount

/-!
# oeis_a347855_lemma23

Topic: elementary_number_theory   Node: 990500f73275

Provenance: formalization of a published result. Source: arXiv:2612.38078 Lemma 23

For natural numbers q and n such that 1 ≤ q and Nat.Coprime q 3, oeis_a347855_residue_count q n ≤ 4 * n / q - 2 * n / q - n / q in natural number division.
-/

lemma oeis_a347855_lemma23_card_residue_bound (M c : ℕ) :
    ((Finset.Icc 1 M).filter (fun s => s ≡ c [MOD 3])).card ≤ (M + 2) / 3 := by
  let f : ℕ → ℕ := fun s => (s + 2) / 3 - 1
  let A := (Finset.Icc 1 M).filter (fun s => s ≡ c [MOD 3])
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro x hx y hy hxy
    simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy
    have hxmod : x % 3 = c % 3 := hx.2
    have hymod : y % 3 = c % 3 := hy.2
    simp only [f] at hxy
    omega
  have hmap : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
  have hsub : A.image f ⊆ Finset.range ((M + 2) / 3) := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
    simp only [A, Finset.mem_filter, Finset.mem_Icc] at hs
    simp only [Finset.mem_range]
    dsimp [f]
    omega
  have hle : (A.image f).card ≤ (M + 2) / 3 := by
    have := Finset.card_le_card hsub
    simpa using this
  exact hmap.symm.trans_le hle

lemma oeis_a347855_lemma23_mod_eq (q r s : ℕ)
    (hqmod : q % 3 = 1 ∨ q % 3 = 2)
    (hmul : (q * s) % 3 = r % 3) :
    let c := if q % 3 = 1 then r % 3 else (3 - r % 3) % 3
    s ≡ c [MOD 3] := by
  intro c
  have hqm : (q % 3) * (s % 3) % 3 = r % 3 := by
    rw [← Nat.mul_mod]
    exact hmul
  have hslt : s % 3 < 3 := Nat.mod_lt s (by norm_num)
  have hrlt : r % 3 < 3 := Nat.mod_lt r (by norm_num)
  rcases hqmod with h1 | h2
  · rw [h1, one_mul, Nat.mod_eq_of_lt hslt] at hqm
    dsimp only [c]
    rw [if_pos h1]
    rw [Nat.ModEq, Nat.mod_eq_of_lt hrlt]
    exact hqm
  · rw [h2] at hqm
    dsimp only [c]
    rw [if_neg (by omega)]
    have hs_cases : s % 3 = 0 ∨ s % 3 = 1 ∨ s % 3 = 2 := by omega
    rcases hs_cases with hs0 | hs1 | hs2
    · rw [hs0] at hqm
      norm_num at hqm
      rw [Nat.ModEq, hs0, ← hqm]
    · rw [hs1] at hqm
      norm_num at hqm
      rw [Nat.ModEq, hs1, ← hqm]
    · rw [hs2] at hqm
      norm_num at hqm
      rw [Nat.ModEq, hs2, ← hqm]

lemma oeis_a347855_lemma23_div_aux (q r : ℕ) (hqpos : 0 < q) (hrlt : r < q) :
    (2 * r / q ≤ 4 * r / q) ∧
      ((4 * r / q + 2) / 3 ≤ 4 * r / q - 2 * r / q) := by
  set d4 := 4 * r / q with hd4
  set d2 := 2 * r / q with hd2
  have h4lt : d4 < 4 := by
    rw [hd4, Nat.div_lt_iff_lt_mul hqpos]
    omega
  have h2lt : d2 < 2 := by
    rw [hd2, Nat.div_lt_iff_lt_mul hqpos]
    omega
  have hrel : d2 < d4 ∨ (d4 = 0 ∧ d2 = 0) := by
    by_cases h2zero : d2 = 0
    · by_cases h4zero : d4 = 0
      · exact Or.inr ⟨h4zero, h2zero⟩
      · have h4pos : 0 < d4 := Nat.pos_of_ne_zero h4zero
        exact Or.inl (by omega)
    · left
      have h2pos : 0 < d2 := Nat.pos_of_ne_zero h2zero
      have h2one : d2 = 1 := by omega
      have hd : 1 ≤ (2 * r) / q := by
        rw [← hd2]
        omega
      have hqle : q ≤ 2 * r := (Nat.one_le_div_iff hqpos).1 hd
      have h4ge2 : 2 ≤ d4 := by
        rw [hd4]
        exact (Nat.le_div_iff_mul_le hqpos).2 (by omega)
      omega
  constructor
  · rcases hrel with hlt | ⟨h40, h20⟩ <;> omega
  · rcases hrel with hlt | ⟨h40, h20⟩ <;> omega

/-- Residue count bound: N_q(n) ≤ 4n/q - 2n/q - n/q for q coprime to 3. -/
theorem oeis_a347855_lemma23 (q n : ℕ) (hq : 1 ≤ q) (hcop : Nat.Coprime q 3) :
    oeis_a347855_residue_count q n ≤ 4 * n / q - 2 * n / q - n / q := by
  have hqpos : 0 < q := by omega
  set b := n / q with hb
  set r := n % q with hr
  have hrlt : r < q := by
    rw [hr]
    exact Nat.mod_lt n hqpos
  have hn : q * b + r = n := by
    rw [hb, hr]
    exact Nat.div_add_mod n q
  have hqmod : q % 3 = 1 ∨ q % 3 = 2 := by
    have hne : q % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have hgcd : 3 ∣ Nat.gcd q 3 := Nat.dvd_gcd hdvd (dvd_refl 3)
      have hg : Nat.gcd q 3 = 1 := hcop
      rw [hg] at hgcd
      omega
    have hlt : q % 3 < 3 := Nat.mod_lt q (by norm_num)
    omega
  let c : ℕ := if q % 3 = 1 then r % 3 else (3 - r % 3) % 3
  set d4 := 4 * r / q with hd4
  set M := 3 * b + d4 with hM
  let A := (Finset.Icc 1 n).filter (fun k => q ∣ n + 3 * k)
  let B := (Finset.Icc 1 M).filter (fun s => s ≡ c [MOD 3])
  have hAB : A.card ≤ B.card := by
    let f : ℕ → ℕ := fun k => (r + 3 * k) / q
    have hdvd : ∀ k ∈ A, q ∣ r + 3 * k := by
      intro k hk
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hk
      have h' : q ∣ (r + 3 * k) + q * b := by
        convert hk.2 using 1
        omega
      exact (Nat.dvd_add_iff_left (dvd_mul_right q b)).mpr h'
    have hinj : Set.InjOn f (A : Set ℕ) := by
      intro k1 hk1 k2 hk2 hf
      have h1 : q * f k1 = r + 3 * k1 := by
        exact Nat.mul_div_cancel' (hdvd k1 hk1)
      have h2 : q * f k2 = r + 3 * k2 := by
        exact Nat.mul_div_cancel' (hdvd k2 hk2)
      have heq : r + 3 * k1 = r + 3 * k2 := by
        rw [← h1, ← h2, hf]
      omega
    have hsub : A.image f ⊆ B := by
      intro s hs
      rcases Finset.mem_image.mp hs with ⟨k, hkA, rfl⟩
      simp only [A, Finset.mem_filter, Finset.mem_Icc] at hkA
      have hdvdk : q ∣ r + 3 * k := hdvd k (by simpa [A] using hkA)
      have hqeq : q * f k = r + 3 * k := Nat.mul_div_cancel' hdvdk
      have hlow : 1 ≤ f k := by
        have hposprod : 0 < q * f k := by rw [hqeq]; omega
        by_contra hz
        have hfz : f k = 0 := by omega
        rw [hfz, mul_zero] at hposprod
        omega
      have hnum_eq : q * (3 * b) + 4 * r = r + 3 * n := by
        rw [← hn]
        ring
      have hle_num : q * f k ≤ q * (3 * b) + 4 * r := by
        calc q * f k = r + 3 * k := hqeq
          _ ≤ r + 3 * n := by omega
          _ = q * (3 * b) + 4 * r := hnum_eq.symm
      have hdivle : f k ≤ (q * (3 * b) + 4 * r) / q := by
        rw [Nat.le_div_iff_mul_le hqpos]
        simpa [mul_comm] using hle_num
      have hcalc : (q * (3 * b) + 4 * r) / q = 3 * b + 4 * r / q := by
        exact Nat.mul_add_div hqpos (3 * b) (4 * r)
      rw [hcalc] at hdivle
      have hup : f k ≤ M := by
        rw [hM, hd4]
        exact hdivle
      have hres : f k ≡ c [MOD 3] := by
        have hm := oeis_a347855_lemma23_mod_eq q r (f k) hqmod (by
          rw [hqeq, Nat.add_mod]
          simp)
        simpa [c] using hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlow, hup⟩, hres⟩
    have hmapped : (A.image f).card = A.card := Finset.card_image_of_injOn hinj
    have hle : (A.image f).card ≤ B.card := Finset.card_le_card hsub
    exact hmapped.symm.trans_le hle
  have hBle : B.card ≤ (M + 2) / 3 := by
    simpa [B] using oeis_a347855_lemma23_card_residue_bound M c
  have hABle : A.card ≤ (M + 2) / 3 := hAB.trans hBle
  have hdaux := oeis_a347855_lemma23_div_aux q r hqpos hrlt
  have hd2le : 2 * r / q ≤ d4 := by
    rw [hd4]
    exact hdaux.1
  have hdivaux : (d4 + 2) / 3 ≤ d4 - 2 * r / q := by
    rw [hd4]
    exact hdaux.2
  have hMdiv : (M + 2) / 3 = b + (d4 + 2) / 3 := by
    have hm : M + 2 = 3 * b + (d4 + 2) := by omega
    rw [hm]
    exact Nat.mul_add_div (by norm_num) b (d4 + 2)
  have hcount_le : A.card ≤ b + (d4 - 2 * r / q) := by
    calc A.card ≤ (M + 2) / 3 := hABle
      _ = b + (d4 + 2) / 3 := hMdiv
      _ ≤ b + (d4 - 2 * r / q) := by omega
  have h4div : 4 * n / q = 4 * b + d4 := by
    have heq : 4 * n = q * (4 * b) + 4 * r := by
      rw [← hn]
      ring
    rw [heq, Nat.mul_add_div hqpos]
  have h2div : 2 * n / q = 2 * b + 2 * r / q := by
    have heq : 2 * n = q * (2 * b) + 2 * r := by
      rw [← hn]
      ring
    rw [heq, Nat.mul_add_div hqpos]
  have hrhs : 4 * n / q - 2 * n / q - n / q = b + (d4 - 2 * r / q) := by
    rw [h4div, h2div, ← hb]
    omega
  change A.card ≤ 4 * n / q - 2 * n / q - n / q
  rw [hrhs]
  exact hcount_le
