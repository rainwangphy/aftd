import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleIslandFillOuterOfBlock
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformNoExtremeFiller
import AFTD.Kb.Tcs.CyclePowerDyadicBlockUniformLeftFiller

/-!
# cycle_power_dyadic_block_uniform_grid_vertex

Topic: combinatorics   Node: 9160d9ae9906

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-02); no claim about the open problem itself.

Let j ≥ 1, D = 2^(j+3), g = 2^j. In a tight, exactly dyadically covered, fully covered integer Boolean class model x at exponent j+3 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis), suppose every root r with |r - p| ≤ 7g and g dividing r - p carries a union of whole g-blocks (x r a = x r (g·⌊a/g⌋) for a < D). Then for every integer t ≤ 7, every k < 7 with t - k ≥ -6 and every 0 < u < g, the class rooted at p + g·t - (g·k + u) does not contain offset g·k + u: a class that is not rooted at a multiple of g (relative to p) does not contain the grid vertex p + g·t in its first seven g-blocks. No island hypothesis is needed.
-/

theorem cycle_power_dyadic_block_uniform_grid_vertex (j : ℕ) (hj : 1 ≤ j) (x : ℤ → ℕ → Bool)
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
    ∀ t : ℤ, t ≤ 7 → ∀ k : ℕ, k < 7 → -6 ≤ t - (k:ℤ) → ∀ u : ℕ, 0 < u → u < 2^j →
      x (p + 2^j * t - ((2^j * k + u : ℕ) : ℤ)) (2^j * k + u) = false := by
  have hD : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have hJ1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have hJ2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have hgpos : 0 < 2^j := by positivity
  have hfil := cycle_power_dyadic_block_uniform_left_filler j hj x htight hexact hcover p hblock
  obtain ⟨hE2, hE4⟩ := cycle_power_dyadic_block_uniform_no_extreme_filler j hj x htight hexact hcover p hblock
  have hpar1 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x q) (htight q)
  have hpar2 := fun q => cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x q) (htight q)
  simp only [Nat.add_sub_cancel] at hpar1
  simp only [show j + 2 - 1 = j + 1 from rfl] at hpar2
  intro t ht7 k hk htk u hu0 hu
  have hroot : p + 2^j * t - ((2^j * k + u : ℕ) : ℤ) = p + 2^j * (t - (k:ℤ)) - (u:ℤ) := by
    push_cast; ring
  rw [hroot]
  obtain ⟨F, hF⟩ : ∃ F : ℤ, F = p + 2^j * (t - (k:ℤ)) - (u:ℤ) := ⟨_, rfl⟩
  rw [← hF]
  have hf := hfil (t - (k:ℤ)) htk (by omega) u hu0 hu
  rw [← hF] at hf
  by_contra hx
  rw [Bool.not_eq_false] at hx
  -- from a = g - 2^w to the extreme root
  have hext : ∀ (w : ℕ), w < j → u = 2^j - 2^w → F = p + 2^j * (t - (k:ℤ) - 1) + 2^w := by
    intro w hw huw
    have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
    rw [hF, huw]; push_cast [Nat.cast_sub hwlt.le]; ring
  interval_cases k
  · simp only [Nat.mul_zero, Nat.zero_add] at hx
    rw [hf.1] at hx; exact Bool.false_ne_true hx
  · simp only [Nat.mul_one] at hx
    have hp := ((hpar1 F) (2^j + u) (by omega)).2 (by omega) hx
    rw [show 2^j + u + 2^(j+3) - 2^(j+1) = 7 * 2^j + u by omega] at hp
    obtain ⟨w, hw, huw⟩ := hf.2 hp
    have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
    have := hE2 (t - 2) (by push_cast at htk; omega) (by omega) w hw
    rw [show p + 2^j * (t - 2) + 2^w = F by rw [hext w hw huw]; push_cast; ring,
      show 2 * 2^j - 2^w = 2^j + u by omega] at this
    rw [this] at hx; exact Bool.false_ne_true hx
  · have hp := ((hpar2 F) (2^j * 2 + u) (by omega)).2 (by omega) hx
    have hq := ((hpar1 F) u (by omega)).1 (by omega)
      (by rw [show u + 2^(j+3) - 2^(j+1) = 2^j * 2 + u + 2^(j+3) - 2^(j+2) by omega]; exact hp)
    rw [hf.1] at hq; exact Bool.false_ne_true hq
  · have hp := ((hpar2 F) (2^j * 3 + u) (by omega)).2 (by omega) hx
    rw [show 2^j * 3 + u + 2^(j+3) - 2^(j+2) = 7 * 2^j + u by omega] at hp
    obtain ⟨w, hw, huw⟩ := hf.2 hp
    have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
    have := hE4 (t - 4) (by push_cast at htk; omega) (by omega) w hw
    rw [show p + 2^j * (t - 4) + 2^w = F by rw [hext w hw huw]; push_cast; ring,
      show 4 * 2^j - 2^w = 2^j * 3 + u by omega] at this
    rw [this] at hx; exact Bool.false_ne_true hx
  · have hq := ((hpar2 F) u (by omega)).1 (by omega)
      (by rw [show u + 2^(j+3) - 2^(j+2) = 2^j * 4 + u by omega]; exact hx)
    rw [hf.1] at hq; exact Bool.false_ne_true hq
  · have hq := ((hpar2 F) (2^j + u) (by omega)).1 (by omega)
      (by rw [show 2^j + u + 2^(j+3) - 2^(j+2) = 2^j * 5 + u by omega]; exact hx)
    have hp := ((hpar1 F) (2^j + u) (by omega)).2 (by omega) hq
    rw [show 2^j + u + 2^(j+3) - 2^(j+1) = 7 * 2^j + u by omega] at hp
    obtain ⟨w, hw, huw⟩ := hf.2 hp
    have hwlt : 2^w < 2^j := Nat.pow_lt_pow_right (by norm_num) hw
    have := hE2 (t - 6) (by push_cast at htk; omega) (by omega) w hw
    rw [show p + 2^j * (t - 6) + 2^w = F by rw [hext w hw huw]; push_cast; ring,
      show 2 * 2^j - 2^w = 2^j + u by omega] at this
    rw [this] at hq; exact Bool.false_ne_true hq
  · have hq := ((hpar1 F) u (by omega)).1 (by omega)
      (by rw [show u + 2^(j+3) - 2^(j+1) = 2^j * 6 + u by omega]; exact hx)
    rw [hf.1] at hq; exact Bool.false_ne_true hq
