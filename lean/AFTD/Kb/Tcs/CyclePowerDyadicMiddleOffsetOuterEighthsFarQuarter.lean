import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.C

/-!
# cycle_power_dyadic_middle_offset_outer_eighths_far_quarter

Topic: combinatorics   Node: 376ebe53bcaf

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-07) as the far-quarter half of cycle_power_dyadic_middle_offset_outer_eighths_outer_full; no claim about the open problem itself.

Far-quarter half of the outer-eighths case of the fold step, no vertex-count hypothesis and no fold hypothesis. Let G = 2^(j+1), D = 8G = 2^(j+4), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+4 (x r a says that the class rooted at r contains offset a). Assume (hinner) every class with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or is exactly the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G). If the class x p contains an offset a in [2G, 3G) and contains the outer eighths [0, G) and [7G, 8G), then it contains the whole quarter [6G, 8G) on the far side: x p (k + 6G) = true for every k < G.
-/

theorem rt1h_rank (j : ℕ) : ∀ n : ℕ, 2 ≤ n → n ≤ 2^j → ∃ i, 1 ≤ i ∧ i ≤ j ∧ 2^(i-1) < n ∧ n ≤ 2^i := by
  induction j with
  | zero => intro n h1 h2; simp at h2; omega
  | succ j ih =>
    intro n h1 h2
    by_cases h : n ≤ 2^j
    · obtain ⟨i, a, b, c, d⟩ := ih n h1 h
      exact ⟨i, a, by omega, c, d⟩
    · exact ⟨j+1, by omega, le_refl _, by simpa using (not_le.mp h), h2⟩

theorem rt1h_own (m : ℕ) (x : ℤ → ℕ → Bool)
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (i : ℕ) (hi : i < m) (r1 r2 : ℤ) (a1 b1 a2 b2 : ℕ) (h1 : a1 < 2^i) (h2 : a2 < 2^i)
    (e1 : b1 = a1 + 2^m - 2^i) (e2 : b2 = a2 + 2^m - 2^i)
    (hv : r1 + (a1:ℤ) = r2 + (a2:ℤ))
    (x1 : x r1 a1 = true) (y1 : x r1 b1 = true) (x2 : x r2 a2 = true) (y2 : x r2 b2 = true) :
    r1 = r2 := by
  subst e1 e2
  have hr1 : (r1 + (a1:ℤ)) - (a1:ℤ) = r1 := by omega
  have hr2 : (r1 + (a1:ℤ)) - (a2:ℤ) = r2 := by omega
  have := cycle_power_exact_pair_unique (2^m) (2^i) x (hexact i hi) (r1 + (a1:ℤ)) a1 a2 h1 h2
    (by rw [hr1]; exact x1) (by rw [hr1]; exact y1) (by rw [hr2]; exact x2) (by rw [hr2]; exact y2)
  subst this
  omega

theorem cycle_power_dyadic_middle_offset_outer_eighths_far_quarter (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+4) (x p) =
      (Finset.range (2^(j+4))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+4, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+4)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+4) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+4)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+1)) (hxa : x p a = true)
    (heighth : ∀ i < 2^(j+1), x p i = true ∧ x p (i + 7*2^(j+1)) = true) :
    ∀ k < 2^(j+1), x p (k + 3*2^(j+2)) = true := by
  have h2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have h3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hD : (2:ℕ)^(j+4) = 8*2^(j+1) := by ring
  have hgpos : 0 < 2^(j+1) := by positivity
  obtain ⟨gg, hg⟩ : ∃ gg, 2^(j+1) = gg := ⟨_, rfl⟩
  have hp3 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+3) →
      (b < 2^(j+2) → x r (b + 2^(j+4) - 2^(j+3)) = true → x r b = true) ∧
      (2^(j+2) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+3)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+3) (by omega) (by omega) (x r) (htight r) b h
  have hp2 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x r (b + 2^(j+4) - 2^(j+2)) = true → x r b = true) ∧
      (2^(j+1) ≤ b → x r b = true → x r (b + 2^(j+4) - 2^(j+2)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+4) (j+2) (by omega) (by omega) (x r) (htight r) b h
  have hP1up : ∀ (r : ℤ) (b : ℕ), 2*gg ≤ b → b < 4*gg → x r b = true → x r (b + 4*gg) = true := by
    intro r b hb1 hb2 hx
    have := (hp3 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+4) - 2^(j+3) = b + 4*gg by omega] at this
  have hP1dn : ∀ (r : ℤ) (b : ℕ), b < 2*gg → x r (b + 4*gg) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp3 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+3) = b + 4*gg by omega])
  have hP2dn : ∀ (r : ℤ) (b : ℕ), b < gg → x r (b + 6*gg) = true → x r b = true := by
    intro r b hb1 hx
    exact (hp2 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+4) - 2^(j+2) = b + 6*gg by omega])
  have hPgen : ∀ (r : ℤ) (i : ℕ), 1 ≤ i → i < j+4 → ∀ b, 2^(i-1) ≤ b → b < 2^i → x r b = true →
      x r (b + 2^(j+4) - 2^i) = true := by
    intro r i hi1 hi b hb1 hb2 hx
    exact ((cycle_power_dyadic_tight_class_parent (j+4) i hi1 hi (x r) (htight r)) b hb2).2 hb1 hx
  have hpow2 : ∀ i : ℕ, 1 ≤ i → 2^i = 2*2^(i-1) := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i-1, by omega⟩
    simp [pow_succ]; ring
  have hx0 : x p 0 = true := (heighth 0 (by omega)).1
  have hxa4 : x p (a + 4*gg) = true := hP1up p a (by omega) (by omega) hxa
  have hxe : x p (a - 2*gg) = true := (heighth (a-2*gg) (by omega)).1
  have hxe6 : x p (a - 2*gg + 6*gg) = true := by
    rwa [show a - 2*gg + 6*gg = a + 4*gg by omega]
  -- the high end of a rank-i pair at p, i ≤ j+1
  have hhigh : ∀ i : ℕ, i ≤ j+1 → ∀ t, t < 2^i → x p (t + 2^(j+4) - 2^i) = true := by
    intro i hi t ht
    have hile : 2^i ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hi
    have := (heighth (t + gg - 2^i) (by omega)).2
    rwa [show t + gg - 2^i + 7*2^(j+1) = t + 2^(j+4) - 2^i by omega] at this
  -- Step 1: the offset 6g
  have h6 : x p (6*gg) = true := by
    by_cases he : a = 2*gg
    · rw [he] at hxa4
      rwa [show 2*gg + 4*gg = 6*gg by omega] at hxa4
    by_contra h6
    obtain ⟨a', ha', hx1, hx2⟩ := hcover (a + 2*gg) (by omega) (by omega) (p + ((2*gg : ℕ):ℤ))
    obtain ⟨r, hr⟩ : ∃ r : ℤ, r = p + ((2*gg : ℕ):ℤ) - (a':ℤ) := ⟨_, rfl⟩
    rw [← hr] at hx1 hx2
    rcases Nat.lt_trichotomy a' (2*gg) with hlt | heq | hgt
    · by_cases hρ : a' + a < 4*gg
      · have hx2' : x r (a'+a-2*gg + 4*gg) = true := by
          rwa [show a'+a-2*gg+4*gg = a'+(a+2*gg) by omega]
        have hlow := hP1dn r _ (by omega) hx2'
        have := rt1h_own (j+4) x hexact (j+3) (by omega) r p (a'+a-2*gg) (a'+a-2*gg+4*gg) a (a+4*gg)
          (by omega) (by omega) (by omega) (by omega) (by omega) hlow hx2' hxa hxa4
        omega
      · have hx2' : x r (a'+a-4*gg + 6*gg) = true := by
          rwa [show a'+a-4*gg+6*gg = a'+(a+2*gg) by omega]
        have hlow := hP2dn r _ (by omega) hx2'
        have := rt1h_own (j+4) x hexact (j+2) (by omega) r p (a'+a-4*gg) (a'+a-4*gg+6*gg) (a-2*gg) (a-2*gg+6*gg)
          (by omega) (by omega) (by omega) (by omega) (by omega) hlow hx2' hxe hxe6
        omega
    · have hrp : r = p := by omega
      rw [hrp, heq] at hx1
      have := hP1up p (2*gg) (by omega) (by omega) hx1
      exact h6 (by rwa [show 2*gg + 4*gg = 6*gg by omega] at this)
    · by_cases h3g : a' < 3*gg
      · have u1 := hP1up r a' (by omega) (by omega) hx1
        have u2 := hP2dn r (a'-2*gg) (by omega) (by rwa [show a'-2*gg+6*gg = a'+4*gg by omega])
        obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+1) (a'-2*gg+1) (by omega) (by omega)
        have hile : 2^i ≤ 2^(j+1) := Nat.pow_le_pow_right (by norm_num) hij
        have hi2 := hpow2 i hi1
        have u3 := hPgen r i hi1 (by omega) (a'-2*gg) (by omega) (by omega) u2
        have := rt1h_own (j+4) x hexact i (by omega) r p (a'-2*gg) (a'-2*gg + 2^(j+4) - 2^i) 0 (0 + 2^(j+4) - 2^i)
          (by omega) (by omega) rfl rfl (by omega) u2 u3 hx0 (hhigh i hij 0 (by omega))
        omega
      · rcases hinner r a' (by omega) (by omega) hx1 with hfull | hisl
        · have hf := hfull (a'+a-4*gg) (by omega)
          have := rt1h_own (j+4) x hexact (j+2) (by omega) r p (a'+a-4*gg) (a'+a-4*gg+3*2^(j+2)) (a-2*gg) (a-2*gg+6*gg)
            (by omega) (by omega) (by omega) (by omega) (by omega) hf.1 hf.2 hxe hxe6
          omega
        · have hb : x r (a'+a-2*gg) = true := by
            rw [hisl _ (by omega)]
            have q1 : 3*2^(j+1) ≤ a'+a-2*gg := by omega
            have q2 : a'+a-2*gg < 5*2^(j+1) := by omega
            simp [q1, q2]
          have hx2' : x r (a'+a-2*gg + 4*gg) = true := by
            rwa [show a'+a-2*gg+4*gg = a'+(a+2*gg) by omega]
          have := rt1h_own (j+4) x hexact (j+3) (by omega) r p (a'+a-2*gg) (a'+a-2*gg+4*gg) a (a+4*gg)
            (by omega) (by omega) (by omega) (by omega) (by omega) hb hx2' hxa hxa4
          omega
  -- Step 2: every offset 6g + k
  intro k hk
  obtain ⟨a', ha', hx1, hx2⟩ := hcover (k + 3*2^(j+2)) (by omega) (by omega) p
  by_cases h0 : a' = 0
  · subst h0
    have e0 : p - ((0:ℕ):ℤ) = p := by simp
    rw [e0, Nat.zero_add] at hx2
    exact hx2
  exfalso
  obtain ⟨i, hi1, hij, hlo, hhi⟩ := rt1h_rank (j+2) (a'+1) (by omega) (by omega)
  have hi2 := hpow2 i hi1
  have u3 := hPgen (p - (a':ℤ)) i hi1 (by omega) a' (by omega) (by omega) hx1
  have hpi : x p (0 + 2^(j+4) - 2^i) = true := by
    rcases Nat.lt_or_ge i (j+2) with hlt | hge
    · exact hhigh i (by omega) 0 (by omega)
    · have : i = j+2 := by omega
      subst this
      rwa [show 0 + 2^(j+4) - 2^(j+2) = 6*gg by omega]
  have := rt1h_own (j+4) x hexact i (by omega) (p - (a':ℤ)) p a' (a' + 2^(j+4) - 2^i) 0 (0 + 2^(j+4) - 2^i)
    (by omega) (by omega) rfl rfl (by omega) hx1 u3 hx0 hpi
  omega
