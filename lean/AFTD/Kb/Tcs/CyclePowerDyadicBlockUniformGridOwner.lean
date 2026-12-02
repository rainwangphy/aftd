import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformNoExtremeFiller
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformLeftFiller
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_block_uniform_grid_owner

Topic: combinatorics   Node: 1a164a76dd9c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then (1) for every integer t with -5 ≤ t ≤ 7 and every e < g there is b ∈ {0, 1} such that the class rooted at p + g·(t - b) contains the offsets g·b + e and g·b + e + 6g (it owns the pair at distance 6g whose left end is the vertex p + g·t + e); (2) for every integer t with -3 ≤ t ≤ 7 and every e < g there is b ∈ {0, 1, 2, 3} such that the class rooted at p + g·(t - b) contains the offsets g·b + e and g·b + e + 4g. No island hypothesis is needed.
-/

theorem cycle_power_dyadic_block_uniform_grid_owner (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧
        x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (hblock : ∀ r : ℤ, p - 7*2^j ≤ r → r ≤ p + 7*2^j → (r - p) % 2^j = 0 →
        ∀ a < 2^(j+3), x r a = x r (2^j * (a / 2^j))) :
    (∀ t : ℤ, -5 ≤ t → t ≤ 7 → ∀ e : ℕ, e < 2^j → ∃ b : ℕ, b < 2 ∧
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e) = true ∧
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e + 6 * 2^j) = true) ∧
    (∀ t : ℤ, -3 ≤ t → t ≤ 7 → ∀ e : ℕ, e < 2^j → ∃ b : ℕ, b < 4 ∧
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e) = true ∧
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e + 4 * 2^j) = true) := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hgz : (0:ℤ) < 2^j := by positivity
  have hfil := cycle_power_dyadic_block_uniform_left_filler j hj x htight hexact hcover p hblock
  obtain ⟨hE2, hE4⟩ := cycle_power_dyadic_block_uniform_no_extreme_filler j hj x htight hexact hcover p hblock
  have hpar1 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hpar1
  -- block uniformity in a usable form
  have hblk : ∀ t : ℤ, -7 ≤ t → t ≤ 7 → ∀ b < 8, ∀ e < 2^j,
      x (p + 2^j * t) (2^j * b + e) = x (p + 2^j * t) (2^j * b) := by
    intro t ht1 ht2 b hb e he
    have h1 : (2:ℤ)^j * (-7) ≤ 2^j * t := mul_le_mul_of_nonneg_left ht1 hgz.le
    have h2 : (2:ℤ)^j * t ≤ 2^j * 7 := mul_le_mul_of_nonneg_left ht2 hgz.le
    have hb7 : 2^j * b ≤ 2^j * 7 := Nat.mul_le_mul_left _ (by omega)
    have := hblock (p + 2^j * t) (by linarith) (by linarith)
      (by rw [show p + 2^j * t - p = 2^j * t by ring]; exact Int.mul_emod_right _ _)
      (2^j * b + e) (by omega)
    rw [Nat.mul_add_div hgpos, Nat.div_eq_of_lt he, Nat.add_zero] at this
    exact this
  -- a multiple of g owning the pair at the grid vertex owns the whole block
  have hown : ∀ (t : ℤ) (b s : ℕ), -7 ≤ t - (b:ℤ) → t - (b:ℤ) ≤ 7 → b + s < 8 → ∀ e : ℕ, e < 2^j →
      x (p + 2^j * t - ((2^j * b : ℕ):ℤ)) (2^j * b) = true →
      x (p + 2^j * t - ((2^j * b : ℕ):ℤ)) (2^j * b + s * 2^j) = true →
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e) = true ∧
      x (p + 2^j * (t - (b:ℤ))) (2^j * b + e + s * 2^j) = true := by
    intro t b s hb1 hb2 hbs e he h0 h1
    have hroot : p + 2^j * t - ((2^j * b : ℕ):ℤ) = p + 2^j * (t - (b:ℤ)) := by push_cast; ring
    rw [hroot] at h0 h1
    constructor
    · rw [hblk _ hb1 hb2 b (by omega) e he]; exact h0
    · rw [show 2^j * b + e + s * 2^j = 2^j * (b + s) + e by ring, hblk _ hb1 hb2 (b+s) hbs e he,
        show 2^j * (b + s) = 2^j * b + s * 2^j by ring]; exact h1
  constructor
  · intro t ht1 ht2 e he
    obtain ⟨a, ha, ha0, ha1⟩ := rt1e_owner (2^(j+3)) (2^(j+1)) x (p + 2^j * t) (hexact (j+1) (by omega) _)
    rcases Nat.eq_zero_or_pos a with h0 | hapos
    · subst h0
      refine ⟨0, by norm_num, ?_⟩
      have := hown t 0 6 (by simp; omega) (by simp; omega) (by norm_num) e he
        (by simpa using ha0) (by rw [show 2^j * 0 + 6 * 2^j = 0 + 2^(j+3) - 2^(j+1) by omega]; simpa using ha1)
      simpa using this
    by_cases hag : a < 2^j
    · rw [(hfil t (by omega) ht2 a hapos hag).1] at ha0; exact (Bool.false_ne_true ha0).elim
    by_cases hage : a = 2^j
    · subst hage
      refine ⟨1, by norm_num, ?_⟩
      have := hown t 1 6 (by push_cast; omega) (by push_cast; omega) (by norm_num) e he
        (by simpa using ha0) (by rw [show 2^j * 1 + 6 * 2^j = 2^j + 2^(j+3) - 2^(j+1) by omega]; simpa using ha1)
      exact this
    · exfalso
      have hroot : p + 2^j * t - (a:ℤ) = p + 2^j * (t - 1) - ((a - 2^j : ℕ):ℤ) := by
        push_cast [Nat.cast_sub (show 2^j ≤ a by omega)]; ring
      have hp := ((hpar1 _) a (by omega)).2 (by omega) ha0
      rw [hroot, show a + 2^(j+3) - 2^(j+1) = 7 * 2^j + (a - 2^j) by omega] at hp
      obtain ⟨w, hw, haw⟩ := (hfil (t-1) (by omega) (by omega) (a - 2^j) (by omega) (by omega)).2 hp
      have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
      have := hE2 (t-2) (by omega) (by omega) w hw
      rw [show p + 2^j * (t-2) + 2^w = p + 2^j * t - (a:ℤ) by
        rw [show a = 2 * 2^j - 2^w by omega]; push_cast [Nat.cast_sub (show 2^w ≤ 2*2^j by omega)]; ring,
        show 2 * 2^j - 2^w = a by omega] at this
      rw [this] at ha0; exact Bool.false_ne_true ha0
  · intro t ht1 ht2 e he
    obtain ⟨a, ha, ha0, ha1⟩ := rt1e_owner (2^(j+3)) (2^(j+2)) x (p + 2^j * t) (hexact (j+2) (by omega) _)
    -- the owner's offset is a multiple of g
    have hmult : ∃ b < 4, a = 2^j * b := by
      by_contra hne
      push Not at hne
      have hn0 := hne 0 (by norm_num); have hn1 := hne 1 (by norm_num)
      have hn2 := hne 2 (by norm_num); have hn3 := hne 3 (by norm_num)
      by_cases c0 : a < 2^j
      · rw [(hfil t (by omega) ht2 a (by omega) c0).1] at ha0; exact Bool.false_ne_true ha0
      by_cases c1 : a < 2 * 2^j
      · have hroot : p + 2^j * t - (a:ℤ) = p + 2^j * (t - 1) - ((a - 2^j : ℕ):ℤ) := by
          push_cast [Nat.cast_sub (show 2^j ≤ a by omega)]; ring
        have hp := ((hpar1 _) a (by omega)).2 (by omega) ha0
        rw [hroot, show a + 2^(j+3) - 2^(j+1) = 7 * 2^j + (a - 2^j) by omega] at hp
        obtain ⟨w, hw, haw⟩ := (hfil (t-1) (by omega) (by omega) (a - 2^j) (by omega) (by omega)).2 hp
        have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
        have := hE2 (t-2) (by omega) (by omega) w hw
        rw [show p + 2^j * (t-2) + 2^w = p + 2^j * t - (a:ℤ) by
          rw [show a = 2 * 2^j - 2^w by omega]; push_cast [Nat.cast_sub (show 2^w ≤ 2*2^j by omega)]; ring,
          show 2 * 2^j - 2^w = a by omega] at this
        rw [this] at ha0; exact Bool.false_ne_true ha0
      by_cases c2 : a < 3 * 2^j
      · have hroot : p + 2^j * t - (a:ℤ) = p + 2^j * (t - 2) - ((a - 2 * 2^j : ℕ):ℤ) := by
          push_cast [Nat.cast_sub (show 2 * 2^j ≤ a by omega)]; ring
        have hp := ((hpar1 (p + 2^j * t - (a:ℤ))) (a - 2 * 2^j) (by omega)).1 (by omega)
          (by rw [show a - 2 * 2^j + 2^(j+3) - 2^(j+1) = a + 2^(j+3) - 2^(j+2) by omega]; exact ha1)
        rw [hroot, (hfil (t-2) (by omega) (by omega) (a - 2 * 2^j) (by omega) (by omega)).1] at hp
        exact Bool.false_ne_true hp
      · have hroot : p + 2^j * t - (a:ℤ) = p + 2^j * (t - 3) - ((a - 3 * 2^j : ℕ):ℤ) := by
          push_cast [Nat.cast_sub (show 3 * 2^j ≤ a by omega)]; ring
        have hp := ha1
        rw [hroot, show a + 2^(j+3) - 2^(j+2) = 7 * 2^j + (a - 3 * 2^j) by omega] at hp
        obtain ⟨w, hw, haw⟩ := (hfil (t-3) (by omega) (by omega) (a - 3 * 2^j) (by omega) (by omega)).2 hp
        have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
        have := hE4 (t-4) (by omega) (by omega) w hw
        rw [show p + 2^j * (t-4) + 2^w = p + 2^j * t - (a:ℤ) by
          rw [show a = 4 * 2^j - 2^w by omega]; push_cast [Nat.cast_sub (show 2^w ≤ 4*2^j by omega)]; ring,
          show 4 * 2^j - 2^w = a by omega] at this
        rw [this] at ha0; exact Bool.false_ne_true ha0
    obtain ⟨b, hb, rfl⟩ := hmult
    refine ⟨b, hb, ?_⟩
    have hb3 : 2^j * b ≤ 2^j * 3 := Nat.mul_le_mul_left _ (by omega)
    exact hown t b 4 (by omega) (by omega) (by omega) e he ha0
      (by rw [show 2^j * b + 4 * 2^j = 2^j * b + 2^(j+3) - 2^(j+2) by omega]; exact ha1)
