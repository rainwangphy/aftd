import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_fold_island_third_neighbour_last_low

Topic: combinatorics   Node: a23c1f74a49b

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-10); no claim about the open problem itself.

Let H = 2^j, D = 16H = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a; no vertex-count hypothesis, no hypothesis on the shapes of other classes). Suppose the class x p contains every offset below H, the offsets 3H, 4H - 1 and 15H, and no offset w with H <= w < 3H. Then the class rooted at p + 3H contains the offset 14H - 1.
-/

theorem cycle_power_dyadic_fold_island_third_neighbour_last_low (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (cB0 : ∀ a < 2^j, x p a = true)
    (c3 : x p (3*2^j) = true) (c4 : x p (4*2^j - 1) = true) (c15 : x p (15*2^j) = true)
    (cno : ∀ w, 2^j ≤ w → w < 3*2^j → x p w = false) :
    x (p + ((3*2^j : ℕ) : ℤ)) (14*2^j - 1) = true := by
  have e1 : (2:ℕ)^(j+1) = 2*2^j := by ring
  have e2 : (2:ℕ)^(j+2) = 4*2^j := by ring
  have e3 : (2:ℕ)^(j+3) = 8*2^j := by ring
  have e4 : (2:ℕ)^(j+4) = 16*2^j := by ring
  have hpos : 0 < 2^j := by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2^j := ⟨_, rfl⟩
  rw [← hH] at cB0 c3 c4 c15 cno e1 e2 e3 e4 hpos ⊢
  have hp2 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x r (b + 2^(j+4) - 2^(j+2)) = true → x r b = true) ∧
      (2^(j+1) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+2)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+2) (by omega) (by omega) (x r) (htight r) b h
  have P2up : ∀ (r : ℤ) (b : ℕ), 2*H ≤ b → b < 4*H → x r b = true → x r (b + 12*H) = true := by
    intro r b hb1 hb2 hx
    have := (hp2 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+2) = b + 12*H by omega] at this
  have P2dn : ∀ (r : ℤ) (b : ℕ), b < 2*H → x r (b + 12*H) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp2 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+2) = b + 12*H by omega])
  have hPgenDn : ∀ (r : ℤ) (i : ℕ), 1 ≤ i → i < j+4 → ∀ b, b < 2^(i-1) →
      x r (b + 2^(j+4) - 2^i) = true → x r b = true := by
    intro r i hi1 hi b hb1 hx
    have hb2 : b < 2^i := lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by norm_num) (by omega))
    exact ((cycle_power_dyadic_tight_class_parent (j+4) i hi1 hi (x r) (htight r)) b hb2).1 hb1 hx
  have hpow2 : ∀ i : ℕ, 1 ≤ i → 2^i = 2*2^(i-1) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
    simp [pow_succ]; ring
  have hend : ∀ r : ℤ, x r (2^(j+4) - 1) = true := by
    intro r
    have := hexact 0 (by omega) r
    simp at this
    exact this.2
  -- a class rooted at p + s, 0 < s < 2^i ≤ 2H (rank i), containing the vertex p + 16H - 1 owns
  -- the rank-i pair at p + 2^i - 1
  have hlast : ∀ (q : ℤ) (s i : ℕ), 1 ≤ i → i ≤ j+2 → 2^(i-1) ≤ s → s < 2^i →
      x q (2^i - 1) = true → x (q + (s:ℤ)) (2^(j+4) - 1 - s) = true → False := by
    intro q s i hi1 hij hs1 hs2 hq hx
    have hi2 := hpow2 i hi1
    have hile : 2^i ≤ 2^(j+2) := Nat.pow_le_pow_right (by norm_num) hij
    have u := hPgenDn (q + (s:ℤ)) i hi1 (by omega) (2^i - 1 - s) (by omega)
      (by rwa [show 2^i - 1 - s + 2^(j+4) - 2^i = 2^(j+4) - 1 - s by omega])
    have := rt1h_own (j+4) x hexact i (by omega) (q + (s:ℤ)) q (2^i - 1 - s) (2^(j+4) - 1 - s)
      (2^i - 1) (2^(j+4) - 1) (by omega) (by omega) (by omega) (by omega) (by omega) u hx hq (hend q)
    omega
  -- claim 1: classes rooted at p + r, 0 < r < H or 2H ≤ r < 4H, miss the vertex p + 16H - 1
  have cl1a : ∀ r : ℕ, 0 < r → r < H → x (p + (r:ℤ)) (2^(j+4) - 1 - r) = true → False := by
    intro r hr0 hr1 hx
    obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank j (r+1) (by omega) (by omega)
    have hile : 2^i ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 := hpow2 i hi1
    exact hlast p r i hi1 (by omega) (by omega) (by omega) (cB0 _ (by omega)) hx
  have cl1b : ∀ r : ℕ, 2*H ≤ r → r < 4*H → x (p + (r:ℤ)) (2^(j+4) - 1 - r) = true → False := by
    intro r hr0 hr1 hx
    exact hlast p r (j+2) (by omega) (by omega)
      (by rw [show j+2-1 = j+1 by omega]; omega) (by omega)
      (by rw [show 2^(j+2) - 1 = 4*H - 1 by omega]; exact c4) hx
  -- claim 2: the class T at p + H contains the offset 15H - 1
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = p + (H:ℤ) := ⟨_, rfl⟩
  have hT15 : x T (15*H - 1) = true := by
    obtain ⟨a, ha, hx1, hx2⟩ := hcover (15*H - 1) (by omega) (by omega) T
    by_cases ha0 : a = 0
    · subst ha0; simpa using hx2
    exfalso
    by_cases haH : a = H
    · have : T - (a:ℤ) = p := by omega
      rw [this, haH, cno H (by omega) (by omega)] at hx1
      exact absurd hx1 (by simp)
    · refine cl1a (H - a) (by omega) (by omega) ?_
      have : p + ((H - a : ℕ) : ℤ) = T - (a:ℤ) := by omega
      rw [this, show 2^(j+4) - 1 - (H - a) = a + (15*H - 1) by omega]; exact hx2
  have hTH : x T (H - 1) = true := by
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · have hH1 : H = 1 := by rw [hH, hj0]; rfl
      have := hexact 0 (by omega) T
      simp at this
      rw [hH1]; exact this.1
    · exact hPgenDn T (j+1) (by omega) (by omega) (H - 1)
        (by rw [show j+1-1 = j by omega]; omega)
        (by rwa [show H - 1 + 2^(j+4) - 2^(j+1) = 15*H - 1 by omega])
  -- claim 1': classes rooted at p + r, H < r < 2H, miss the vertex p + 16H - 1
  have cl1c : ∀ r : ℕ, H < r → r < 2*H → x (p + (r:ℤ)) (2^(j+4) - 1 - r) = true → False := by
    intro r hr0 hr1 hx
    have u := hPgenDn (p + (r:ℤ)) (j+1) (by omega) (by omega) (2*H - 1 - r)
      (by rw [show j+1-1 = j by omega]; omega)
      (by rwa [show 2*H - 1 - r + 2^(j+4) - 2^(j+1) = 2^(j+4) - 1 - r by omega])
    have := rt1h_own (j+4) x hexact (j+1) (by omega) (p + (r:ℤ)) T (2*H - 1 - r) (2^(j+4) - 1 - r)
      (H - 1) (15*H - 1) (by omega) (by omega) (by omega) (by omega) (by omega) u hx hTH hT15
    omega
  -- claim 3: T contains [0, 2H)
  have hTlow : ∀ b < 2*H, x T b = true := by
    intro b hb
    obtain ⟨a, ha, hx1, hx2⟩ := hcover (15*H - 1 - b) (by omega) (by omega) (T + (b:ℤ))
    by_cases hab : a = b
    · have : T + (b:ℤ) - (a:ℤ) = T := by omega
      rw [this, hab] at hx1; exact hx1
    exfalso
    have hx2' : x (p + ((H + b - a : ℕ) : ℤ)) (2^(j+4) - 1 - (H + b - a)) = true := by
      have : p + ((H + b - a : ℕ) : ℤ) = T + (b:ℤ) - (a:ℤ) := by omega
      rw [this, show 2^(j+4) - 1 - (H + b - a) = a + (15*H - 1 - b) by omega]; exact hx2
    by_cases h0 : a = H + b
    · have : T + (b:ℤ) - (a:ℤ) = p := by omega
      rw [this, h0, cno (H + b) (by omega) (by omega)] at hx1
      exact absurd hx1 (by simp)
    by_cases h1 : H + b - a < H
    · exact cl1a _ (by omega) h1 hx2'
    by_cases h2 : H + b - a < 2*H
    · exact cl1c _ (by omega) h2 hx2'
    · exact cl1b _ (by omega) (by omega) hx2'
  -- claim 4: T misses the offset 2H
  have hT2 : x T (2*H) = false := by
    by_contra hne
    have hx : x T (2*H) = true := by simpa using hne
    have u := P2up T (2*H) (by omega) (by omega) hx
    have := rt1h_own (j+4) x hexact (j+2) (by omega) T p (2*H) (2*H + 12*H) (3*H) (15*H)
      (by omega) (by omega) (by omega) (by omega) (by push_cast; omega) hx u c3 c15
    omega
  -- final cover: the pair (p + 3H, p + 17H - 1)
  obtain ⟨a, ha, hx1, hx2⟩ := hcover (14*H - 1) (by omega) (by omega) (p + ((3*H : ℕ) : ℤ))
  by_cases ha0 : a = 0
  · subst ha0; simpa using hx2
  exfalso
  by_cases ha2 : a = 2*H
  · have : p + ((3*H : ℕ) : ℤ) - (a:ℤ) = T := by push_cast; omega
    rw [this, ha2, hT2] at hx1
    exact absurd hx1 (by simp)
  · obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+1) (2*H - a + 1) (by omega) (by omega)
    have hile : 2^i ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hij
    have hi2 := hpow2 i hi1
    refine hlast T (2*H - a) i hi1 (by omega) (by omega) (by omega) (hTlow _ (by omega)) ?_
    have : T + ((2*H - a : ℕ) : ℤ) = p + ((3*H : ℕ) : ℤ) - (a:ℤ) := by push_cast; omega
    rw [this, show 2^(j+4) - 1 - (2*H - a) = a + (14*H - 1) by omega]; exact hx2
