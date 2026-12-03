import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicRankOfLeTwoPow

/-!
# cycle_power_dyadic_middle_island_adjacent_roots

Topic: combinatorics   Node: c472c3489f6f

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-03); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose the class rooted at p is the island [0, g) ∪ [3g, 5g) ∪ [7g, D). Then (1) for 0 < s < g the class rooted at p + s contains no offset b ≥ 7g with s + b < 8g (no vertex of the island's last g-block through a high offset); (2) for 0 < s < g the class rooted at p - s contains no offset b with s ≤ b < g; (3) the class rooted at p + g contains the offsets g - 1 and 7g - 1; (4) the class rooted at p - g contains the offsets g and 7g.
-/

theorem cycle_power_dyadic_middle_island_adjacent_roots (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hI : ∀ b < 2^(j+3), x p b =
      (decide (b < 2^j) || (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))) :
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j → x (p + (s:ℤ)) b = false) ∧
    (∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false) ∧
    x (p + 2^j) (2^j - 1) = true ∧ x (p + 2^j) (7*2^j - 1) = true ∧
    x (p - 2^j) (2^j) = true ∧ x (p - 2^j) (7*2^j) = true := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hg2 : 2 ≤ 2^j := by
    calc 2 = 2^1 := by norm_num
      _ ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hj
  have hA1 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, 7*2^j ≤ b → s + b < 8*2^j →
      x (p + (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := cycle_power_dyadic_rank_of_le_two_pow j (8*2^j - b) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 : 2^i = 2 * 2^(i-1) := by
      obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
      simp [pow_succ]; ring
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p + (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    -- offset of the parent
    set a := b + 2^i - 8*2^j with ha
    have hab : a + 2^(j+3) - 2^i = b := by omega
    have hxa : x (p + (s:ℤ)) a = true :=
      (hpar a (by omega)).1 (by omega) (by rw [hab]; exact hx)
    have e1 : p + (s:ℤ) = (p + ((s + a : ℕ):ℤ)) - (a:ℤ) := by push_cast; ring
    have e2 : p = (p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ) := by ring
    have h1 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) a = true := by rw [← e1]; exact hxa
    have h2 : x ((p + ((s + a : ℕ):ℤ)) - (a:ℤ)) (a + 2^(j+3) - 2^i) = true := by
      rw [← e1, hab]; exact hx
    have h3 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a) = true := by
      rw [← e2, hI _ (by omega)]; simp; left; left; omega
    have h4 : x ((p + ((s + a : ℕ):ℤ)) - ((s + a : ℕ):ℤ)) (s + a + 2^(j+3) - 2^i) = true := by
      rw [← e2, hI _ (by omega)]; simp; right; omega
    have := huniq _ a (s + a) (by omega) (by omega) h1 h2 h3 h4
    omega
  have hA3 : ∀ s : ℕ, 0 < s → s < 2^j → ∀ b : ℕ, s ≤ b → b < 2^j → x (p - (s:ℤ)) b = false := by
    intro s hs0 hsg b hb1 hb2
    by_contra hx
    rw [Bool.not_eq_false] at hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := cycle_power_dyadic_rank_of_le_two_pow j (b + 1) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hpar := cycle_power_dyadic_tight_class_parent (j+3) i hi1 (by omega) (x (p - (s:ℤ))) (htight _)
    have huniq := cycle_power_exact_pair_unique (2^(j+3)) (2^i) x (hexact i (by omega))
    have hxb : x (p - (s:ℤ)) (b + 2^(j+3) - 2^i) = true := (hpar b (by omega)).2 (by omega) hx
    have e1 : p - (s:ℤ) = (p + ((b - s : ℕ):ℤ)) - (b:ℤ) := by
      push_cast [Nat.cast_sub hb1]; ring
    have e2 : p = (p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ) := by ring
    have h1 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) b = true := by rw [← e1]; exact hx
    have h2 : x ((p + ((b - s : ℕ):ℤ)) - (b:ℤ)) (b + 2^(j+3) - 2^i) = true := by
      rw [← e1]; exact hxb
    have h3 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s) = true := by
      rw [← e2, hI _ (by omega)]; simp; left; left; omega
    have h4 : x ((p + ((b - s : ℕ):ℤ)) - ((b - s : ℕ):ℤ)) (b - s + 2^(j+3) - 2^i) = true := by
      rw [← e2, hI _ (by omega)]; simp; right; omega
    have := huniq _ b (b - s) (by omega) (by omega) h1 h2 h3 h4
    omega
  have hparJ := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hparJ
  have hR : x (p + 2^j) (7*2^j - 1) = true := by
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (7*2^j - 1) (by omega) (by omega) (p + 2^j)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0; simpa using ha1
    · exfalso
      by_cases hag : a = 2^j
      · subst hag
        rw [show p + (2:ℤ)^j - ((2^j : ℕ):ℤ) = p by push_cast; ring, hI _ (by omega)] at ha0
        simp at ha0
      · have := hA1 (2^j - a) (by omega) (by omega) (a + (7*2^j - 1)) (by omega) (by omega)
        rw [show p + ((2^j - a : ℕ):ℤ) = p + 2^j - (a:ℤ) by
          push_cast [Nat.cast_sub (show a ≤ 2^j by omega)]; ring] at this
        rw [this] at ha1; exact Bool.false_ne_true ha1
  have hL : x (p - 2^j) (2^j) = true := by
    obtain ⟨a, ha, ha0, ha1⟩ := hcover (7*2^j - 1) (by omega) (by omega) p
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · exfalso; subst h0
      rw [show p - ((0:ℕ):ℤ) = p by simp, hI _ (by omega)] at ha1
      simp at ha1; omega
    · by_cases hag : a = 2^j
      · subst hag
        rw [show p - ((2^j : ℕ):ℤ) = p - (2:ℤ)^j by push_cast; ring] at ha0
        exact ha0
      · exfalso
        have := hA3 a hapos (by omega) a (le_refl _) (by omega)
        rw [this] at ha0; exact Bool.false_ne_true ha0
  refine ⟨hA1, hA3, ?_, hR, hL, ?_⟩
  · have := ((hparJ (p + 2^j)) (2^j - 1) (by omega)).1 (by omega)
    apply this
    rw [show 2^j - 1 + 2^(j+3) - 2^(j+1) = 7*2^j - 1 by omega]; exact hR
  · have := ((hparJ (p - 2^j)) (2^j) (by omega)).2 (by omega) hL
    rw [show 2^j + 2^(j+3) - 2^(j+1) = 7*2^j by omega] at this; exact this
