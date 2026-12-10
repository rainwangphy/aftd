import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_fold_island_third_neighbour_outer_eighths_false

Topic: combinatorics   Node: c9ca103a915c

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-10); no claim about the open problem itself.

Let H = 2^j, D = 16H = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis, no hypothesis on the shapes of other classes). Suppose the class x p contains the offsets 3H, 12H and 15H and does not contain 14H, and the class rooted at p + 3H contains the outer eighths [0, 2H) and [14H, 16H) completely and does not contain the offset 11H. Then a contradiction follows: no such model exists (the conclusion is False).
-/

theorem cycle_power_dyadic_fold_island_third_neighbour_outer_eighths_false (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (c3 : x p (3*2^j) = true) (c12 : x p (12*2^j) = true) (c15 : x p (15*2^j) = true)
    (c14 : x p (14*2^j) = false)
    (hR : ∀ i < 2^(j+1), x (p + ((3*2^j : ℕ) : ℤ)) i = true ∧
      x (p + ((3*2^j : ℕ) : ℤ)) (i + 14*2^j) = true)
    (hR11 : x (p + ((3*2^j : ℕ) : ℤ)) (11*2^j) = false) : False := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have e4 : (2:ℕ)^(j+4) = 16*2^j := by ring
  have hpos : 0 < 2^j := by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2^j := ⟨_, rfl⟩
  rw [← hH] at c3 c12 c15 c14 hR hR11 e1 e2 e3 e4 hpos
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = p + ((3*H : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hRdef] at hR hR11
  have hp3 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+3) →
      (b < 2^(j+2) → x r (b + 2^(j+4) - 2^(j+3)) = true → x r b = true) ∧
      (2^(j+2) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+3)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega) (by omega) (x r) (htight r) b h
  have hp2 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x r (b + 2^(j+4) - 2^(j+2)) = true → x r b = true) ∧
      (2^(j+1) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+2)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+2) (by omega) (by omega) (x r) (htight r) b h
  have P3up : ∀ (r : ℤ) (b : ℕ), 4*H ≤ b → b < 8*H → x r b = true → x r (b + 8*H) = true := by
    intro r b hb1 hb2 hx
    have := (hp3 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+3) = b + 8*H by omega] at this
  have P3dn : ∀ (r : ℤ) (b : ℕ), b < 4*H → x r (b + 8*H) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp3 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+3) = b + 8*H by omega])
  have P2up : ∀ (r : ℤ) (b : ℕ), 2*H ≤ b → b < 4*H → x r b = true → x r (b + 12*H) = true := by
    intro r b hb1 hb2 hx
    have := (hp2 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+2) = b + 12*H by omega] at this
  have P2dn : ∀ (r : ℤ) (b : ℕ), b < 2*H → x r (b + 12*H) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp2 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+2) = b + 12*H by omega])
  have hPgen : ∀ (r : ℤ) (i : ℕ), 1 ≤ i → i < j+4 → ∀ b, 2^(i-1) ≤ b → b < 2^i → x r b = true →
      x r (b + 2^(j+4) - 2^i) = true := by
    intro r i hi1 hi b hb1 hb2 hx
    exact ((cycle_power_dyadic_tight_class_parent (j+4) i hi1 hi (x r) (htight r)) b hb2).2 hb1 hx
  have hpow2 : ∀ i : ℕ, 1 ≤ i → 2^i = 2*2^(i-1) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
    simp [pow_succ]; ring
  have c0 : x p 0 = true := P2dn p 0 (by omega) (by simpa using c12)
  have hRH : x R H = true := (hR H (by omega)).1
  have hR15 : x R (H + 14*H) = true := (hR H (by omega)).2
  -- step 1: the class R contains the offset 13H
  have hR13 : x R (13*H) = true := by
    obtain ⟨a, ha, hx1, hx2⟩ := hcover (13*H) (by omega) (by omega) R
    by_cases ha0 : a = 0
    · subst ha0; simpa using hx2
    exfalso
    by_cases ha2 : a < 2*H
    · obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+1) (a+1) (by omega) (by omega)
      have hile : 2^i ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hij
      have hi2 := hpow2 i hi1
      have u := hPgen (R - (a:ℤ)) i hi1 (by omega) a (by omega) (by omega) hx1
      have hRi : x R (0 + 2^(j+4) - 2^i) = true := by
        have := (hR (2*H - 2^i) (by omega)).2
        rwa [show 2*H - 2^i + 14*H = 0 + 2^(j+4) - 2^i by omega] at this
      have := rt1h_own (j+4) x hexact i (by omega) (R - (a:ℤ)) R a (a + 2^(j+4) - 2^i) 0 (0 + 2^(j+4) - 2^i)
        (by omega) (by omega) rfl rfl (by push_cast; omega) hx1 u (hR 0 (by omega)).1 hRi
      omega
    · have u := P2up (R - (a:ℤ)) a (by omega) (by omega) hx1
      have := rt1h_own (j+4) x hexact (j+2) (by omega) (R - (a:ℤ)) p a (a + 12*H) (3*H) (15*H)
        (by omega) (by omega) (by omega) (by omega) (by push_cast at hRdef ⊢; omega) hx1 u c3 c15
      push_cast at hRdef; omega
  -- step 2: the pair (p + 4H, p + 14H) has no coverer
  obtain ⟨a, ha, hx1, hx2⟩ := hcover (10*H) (by omega) (by omega) (R + (H:ℤ))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = R + (H:ℤ) - (a:ℤ) := ⟨_, rfl⟩
  rw [← hQ] at hx1 hx2
  by_cases haH : a = H
  · have : Q = R := by omega
    rw [this, haH, show H + 10*H = 11*H by omega, hR11] at hx2
    exact absurd hx2 (by simp)
  by_cases ha2 : a < 2*H
  · have u1 := P3dn Q (a + 2*H) (by omega) (by rwa [show a + 2*H + 8*H = a + 10*H by omega])
    have u2 := P2up Q (a + 2*H) (by omega) (by omega) u1
    have := rt1h_own (j+4) x hexact (j+1) (by omega) Q R a (a + 2*H + 12*H) H (H + 14*H)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx1 u2 hRH hR15
    omega
  by_cases ha4 : a < 4*H
  · have u := P2up Q a (by omega) (by omega) hx1
    have := rt1h_own (j+4) x hexact (j+2) (by omega) Q R a (a + 12*H) H (13*H)
      (by omega) (by omega) (by omega) (by omega) (by omega) hx1 u hRH hR13
    omega
  by_cases ha4' : a = 4*H
  · have : Q = p := by push_cast at hRdef; omega
    rw [this, ha4', show 4*H + 10*H = 14*H by omega, c14] at hx2
    exact absurd hx2 (by simp)
  · have u1 := P3up Q a (by omega) (by omega) hx1
    have u2 := P2dn Q (a - 4*H) (by omega) (by rwa [show a - 4*H + 12*H = a + 8*H by omega])
    have := rt1h_own (j+4) x hexact (j+2) (by omega) Q p (a - 4*H) (a + 8*H) 0 (12*H)
      (by omega) (by omega) (by omega) (by omega) (by push_cast at hRdef; omega) u2 u1 c0 c12
    push_cast at hRdef; omega
