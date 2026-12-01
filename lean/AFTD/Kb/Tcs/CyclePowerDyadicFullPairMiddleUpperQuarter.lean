import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints

/-!
# cycle_power_dyadic_full_pair_middle_upper_quarter

Topic: combinatorics   Node: 814bf8e750af

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer equivalence covers of the cycle power induce. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Let m >= 2, D = 2^m, H = 2^(m-1), Q = 2^(m-2). In a tight (class weight = size, i.e. parent-closed in the dyadic tree), exactly dyadically covered (every pair at distance 2^m - 2^i, i < m, lies in exactly one class) and fully covered (every pair at distance 1..2^m-1 lies in some class) integer Boolean class model x at exponent m (x r a says the class rooted at r contains offset a, 0 <= a < 2^m); no vertex-count hypothesis, suppose the classes rooted at p and p + D are full (contain every offset < D). Then the class rooted at p + H contains offset H - 1 and every offset H - 1 + d with 1 <= d <= Q, i.e. the whole upper middle quarter [H, H + Q).
-/

theorem nat_dyadic_block_of_lt_two_pow (n b : ℕ) (hb : 1 ≤ b) (hbn : b < 2^n) :
    ∃ i, 1 ≤ i ∧ i ≤ n ∧ 2^(i-1) ≤ b ∧ b < 2^i := by
  induction n with
  | zero => simp at hbn; omega
  | succ n ih =>
    by_cases h : b < 2^n
    · obtain ⟨i, h1, h2, h3, h4⟩ := ih h
      exact ⟨i, h1, by omega, h3, h4⟩
    · exact ⟨n+1, by omega, le_refl _, by simpa using (not_lt.mp h), hbn⟩

theorem cycle_power_dyadic_full_pair_middle_upper_quarter (m : ℕ) (hm : 2 ≤ m) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (h0 : ∀ a < 2^m, x p a = true) (h1 : ∀ a < 2^m, x (p + 2^m) a = true) :
    x (p + 2^(m-1)) (2^(m-1) - 1) = true ∧
    ∀ d, 1 ≤ d → d ≤ 2^(m-2) → x (p + 2^(m-1)) (2^(m-1) - 1 + d) = true := by
  -- dyadic sizes
  have hH : (2:ℕ)^m = 2 * 2^(m-1) := by
    rw [← pow_succ']; congr 1; omega
  have hQ : (2:ℕ)^(m-1) = 2 * 2^(m-2) := by
    rw [← pow_succ']; congr 1; omega
  have hQpos : 0 < 2^(m-2) := by positivity
  have hpar := fun q i hi1 him => cycle_power_dyadic_tight_class_parent m i hi1 him (x q) (htight q)
  have huniq := fun i (hi : i < m) => cycle_power_exact_pair_unique (2^m) (2^i) x (hexact i hi)
  have hend := cycle_power_dyadic_exact_endpoints m (by omega) x hexact
  -- casts
  have hDz : ((2:ℤ))^m = ((2^m : ℕ) : ℤ) := by push_cast; rfl
  have hHz : ((2:ℤ))^(m-1) = ((2^(m-1) : ℕ) : ℤ) := by push_cast; rfl
  have hHi : ((2:ℤ))^m = 2 * (2:ℤ)^(m-1) := by rw [← pow_succ']; congr 1; omega
  -- the cover analysis of the pair (p + D - 1, p + D - 1 + d)
  have key : ∀ d, 1 ≤ d → d ≤ 2^(m-2) → ∃ a : ℕ, 2^(m-2) ≤ a ∧ a < 2^(m-1) ∧ 2^(m-1) ≤ a + d ∧
      x (p + 2^m - 1 - (a:ℤ)) a = true ∧ x (p + 2^m - 1 - (a:ℤ)) (a + d) = true := by
    intro d hd1 hdQ
    obtain ⟨a, ha, hx0, hx1⟩ := hcover d hd1 (by omega) (p + 2^m - 1)
    set r : ℤ := p + 2^m - 1 - (a:ℤ) with hr
    -- (i) a + d low is impossible: owned by the full class at p + D
    have hlow : 2^(m-1) ≤ a + d := by
      by_contra hlt; push Not at hlt
      obtain ⟨i, hi1, him, hib, hbi⟩ := nat_dyadic_block_of_lt_two_pow (m-1) (a+d) (by omega) hlt
      have hpi := (hpar r i hi1 (by omega) (a+d) hbi).2 hib hx1
      have := huniq i (by omega) (p + 2^m - 1 + d) (a+d) (d-1) hbi (by omega)
        (by rw [show p + 2^m - 1 + (d:ℤ) - ((a+d : ℕ) : ℤ) = r by rw [hr]; push_cast; ring]; exact hx1)
        (by rw [show p + 2^m - 1 + (d:ℤ) - ((a+d : ℕ) : ℤ) = r by rw [hr]; push_cast; ring]; exact hpi)
        (by rw [show p + 2^m - 1 + (d:ℤ) - ((d-1 : ℕ) : ℤ) = p + 2^m by push_cast [Nat.cast_sub hd1]; ring]
            exact h1 _ (by omega))
        (by rw [show p + 2^m - 1 + (d:ℤ) - ((d-1 : ℕ) : ℤ) = p + 2^m by push_cast [Nat.cast_sub hd1]; ring]
            exact h1 _ (by have : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
                           omega))
      omega
    -- (ii) a high is impossible: owned by the full class at p
    have hahigh : a < 2^(m-1) := by
      by_contra hge; push Not at hge
      obtain ⟨i, hi1, him, hib, hbi⟩ := nat_dyadic_block_of_lt_two_pow (m-1) (2^m - 1 - a) (by omega) (by omega)
      have hi2 : 2^(i-1) * 2 = 2^i := by rw [← pow_succ]; congr 1; omega
      have him' : 2^i ≤ 2^m := Nat.pow_le_pow_right (by norm_num) (by omega)
      set a' := a + 2^i - 2^m with ha'
      have ha'lt : a' < 2^(i-1) := by omega
      have hpi := (hpar r i hi1 (by omega) a' (by omega)).1 ha'lt
        (by rw [show a' + 2^m - 2^i = a by omega]; exact hx0)
      have := huniq i (by omega) (p + 2^i - 1) a' (2^i - 1) (by omega) (by omega)
        (by rw [show p + 2^i - 1 - ((a' : ℕ) : ℤ) = r by
              rw [hr, ha']; push_cast [Nat.cast_sub (show 2^m ≤ a + 2^i by omega)]; ring]
            exact hpi)
        (by rw [show p + 2^i - 1 - ((a' : ℕ) : ℤ) = r by
              rw [hr, ha']; push_cast [Nat.cast_sub (show 2^m ≤ a + 2^i by omega)]; ring,
              show a' + 2^m - 2^i = a by omega]
            exact hx0)
        (by rw [show p + 2^i - 1 - ((2^i - 1 : ℕ) : ℤ) = p by
              push_cast [Nat.cast_sub (show 1 ≤ 2^i from Nat.one_le_two_pow)]; ring]
            exact h0 _ (by omega))
        (by rw [show p + 2^i - 1 - ((2^i - 1 : ℕ) : ℤ) = p by
              push_cast [Nat.cast_sub (show 1 ≤ 2^i from Nat.one_le_two_pow)]; ring]
            exact h0 _ (by omega))
      omega
    exact ⟨a, by omega, hahigh, hlow, hx0, hx1⟩
  -- step 1: d = 1 pins the root p + H
  obtain ⟨a1, -, ha1H, ha1d, hx10, hx11⟩ := key 1 le_rfl (by omega)
  have ha1 : a1 = 2^(m-1) - 1 := by omega
  have hroot : p + 2^m - 1 - (a1:ℤ) = p + 2^(m-1) := by
    rw [ha1]; push_cast [Nat.cast_sub (show 1 ≤ 2^(m-1) from Nat.one_le_two_pow)]
    rw [hHi]; ring
  rw [hroot] at hx10 hx11
  refine ⟨by rw [← ha1]; exact hx10, ?_⟩
  intro d hd1 hdQ
  obtain ⟨a, haQ, haH, had, hx0, hx1⟩ := key d hd1 hdQ
  -- both (root, offset) pairs own the rank-(m-1) pair at left end p + D - 1
  have hHm : (2:ℕ)^m - 2^(m-1) = 2^(m-1) := by omega
  have hpa := (hpar _ (m-1) (by omega) (by omega) a haH).2 (by rw [show m - 1 - 1 = m - 2 by omega]; exact haQ) hx0
  have hown : x (p + 2^(m-1)) (2^(m-1) - 1 + 2^m - 2^(m-1)) = true := by
    rw [show 2^(m-1) - 1 + 2^m - 2^(m-1) = 2^m - 1 by omega]; exact (hend _).2
  have := huniq (m-1) (by omega) (p + 2^m - 1) a (2^(m-1) - 1) haH (by omega) hx0 hpa
    (by rw [show p + 2^m - 1 - ((2^(m-1) - 1 : ℕ) : ℤ) = p + 2^(m-1) by
          push_cast [Nat.cast_sub (show 1 ≤ 2^(m-1) from Nat.one_le_two_pow)]
          rw [hHi]; ring]
        rw [← ha1]; exact hx10)
    (by rw [show p + 2^m - 1 - ((2^(m-1) - 1 : ℕ) : ℤ) = p + 2^(m-1) by
          push_cast [Nat.cast_sub (show 1 ≤ 2^(m-1) from Nat.one_le_two_pow)]
          rw [hHi]; ring]
        exact hown)
  subst this
  have hroot' : p + 2^m - 1 - ((2^(m-1) - 1 : ℕ) : ℤ) = p + 2^(m-1) := by
    push_cast [Nat.cast_sub (show 1 ≤ 2^(m-1) from Nat.one_le_two_pow)]
    rw [hHi]; ring
  rw [hroot'] at hx1
  exact hx1
