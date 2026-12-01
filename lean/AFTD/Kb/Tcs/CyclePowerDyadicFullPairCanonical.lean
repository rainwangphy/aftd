import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicFullPairMiddleFull
import AFTD.Kb.Tcs.CyclePowerDyadicFullTripleMiddleFree
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjection
import AFTD.Kb.Tcs.CyclePowerDyadicOuterProjectionModel

/-!
# cycle_power_dyadic_full_pair_canonical

Topic: combinatorics   Node: f18e42ec8201

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer equivalence covers of the cycle power induce. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Two full classes at distance 2^(k+1) force the canonical dyadic structure between them. In a tight (class weight = size, i.e. parent-closed in the dyadic tree), exactly dyadically covered (every pair at distance 2^m - 2^i, i < m, lies in exactly one class) and fully covered (every pair at distance 1..2^m-1 lies in some class) integer Boolean class model x at exponent k+1 (x r a says the class rooted at r contains offset a, 0 <= a < 2^m); no vertex-count hypothesis, suppose the classes rooted at p and p + 2^(k+1) are full. Then for every v <= k and every 0 < s < 2^(k+1) with s mod 2^(v+1) = 2^v (2-adic valuation v), the class rooted at p + s is exactly [0, 2^v) ∪ [2^(k+1) - 2^v, 2^(k+1)); in particular the class at p + 2^k is full.
-/

theorem cycle_power_dyadic_full_pair_canonical (k : ℕ) : ∀ (x : ℤ → ℕ → Bool),
    (∀ p, cycle_power_dyadic_class_weight (k+1) (x p) =
      (Finset.range (2^(k+1))).sum (fun a => (x p a).toNat)) →
    (∀ i < k+1, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(k+1)-2^i)).toNat) = 1) →
    (∀ d : ℕ, 1 ≤ d → d < 2^(k+1) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(k+1)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true) →
    ∀ (p : ℤ), (∀ a < 2^(k+1), x p a = true) → (∀ a < 2^(k+1), x (p + 2^(k+1)) a = true) →
    ∀ v ≤ k, ∀ s : ℕ, 0 < s → s < 2^(k+1) → s % 2^(v+1) = 2^v →
      ∀ a < 2^(k+1), x (p + s) a = (decide (a < 2^v) || decide (2^(k+1) - 2^v ≤ a)) := by
  induction k with
  | zero =>
    intro x htight hexact hcover p h0 h1 v hv s hs0 hs hmod a ha
    have hend := cycle_power_dyadic_exact_endpoints 1 le_rfl x hexact (p + s)
    have hv0 : v = 0 := by omega
    subst hv0
    interval_cases a
    · simp [hend.1]
    · simpa using hend.2
  | succ k ih =>
    intro x htight hexact hcover p h0 h1 v hv s hs0 hs hmod a ha
    rw [show k + 1 + 1 = k + 2 from rfl] at htight hexact hcover h0 h1 hs ha ⊢
    have e1 : (2:ℕ)^(k+1) = 2 * 2^k := by ring
    have e2 : (2:ℕ)^(k+2) = 4 * 2^k := by ring
    have ez1 : ((2:ℤ))^(k+1) = ((2^(k+1) : ℕ) : ℤ) := by push_cast; rfl
    have ez2 : ((2:ℤ))^(k+2) = ((2^(k+2) : ℕ) : ℤ) := by push_cast; rfl
    have hkpos : 0 < 2^k := by positivity
    -- the middle class is full
    have hmid : ∀ a < 2^(k+2), x (p + 2^(k+1)) a = true := by
      have := cycle_power_dyadic_full_pair_middle_full (k+2) (by omega) x htight hexact hcover p h0 h1
      simpa using this
    -- the outer projection is a model one exponent lower
    set z : ℤ → ℕ → Bool := fun q => cycle_power_dyadic_outer_projection (k+2) k (x q) with hzdef
    have hz := cycle_power_dyadic_outer_projection_model (k+1) k (by omega) x htight hexact hcover
    obtain ⟨hzt, hze, hzc⟩ := hz
    have hzval : ∀ q b, z q b = if b < 2^k then x q b else x q (b + 2^(k+2) - 2^(k+1)) := by
      intro q b; rfl
    have hzfull : ∀ q, (∀ a < 2^(k+2), x q a = true) → ∀ b < 2^(k+1), z q b = true := by
      intro q hq b hb
      rw [hzval]; split_ifs
      · exact hq _ (by omega)
      · exact hq _ (by omega)
    have hzp := hzfull p h0
    have hzm := hzfull _ hmid
    have hz1 := hzfull _ h1
    have IH1 := ih z hzt hze hzc p hzp hzm
    have IH2 := ih z hzt hze hzc (p + 2^(k+1)) hzm
      (by rw [show p + 2^(k+1) + 2^(k+1) = p + 2^(k+2) by ring]; exact hz1)
    have hpv : 0 < 2^v := by positivity
    by_cases hvk : v = k+1
    · subst hvk
      have hsH : s = 2^(k+1) := by
        rw [Nat.mod_eq_of_lt hs] at hmod; exact hmod
      subst hsH
      rw [show ((2^(k+1) : ℕ) : ℤ) = (2:ℤ)^(k+1) by push_cast; rfl, hmid a ha]
      symm; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hvk' : v ≤ k := by omega
    have hvle : 2^v ≤ 2^k := Nat.pow_le_pow_right (by norm_num) hvk'
    have hdvd : 2^(k+1) = 2^(v+1) * 2^(k-v) := by rw [← pow_add]; congr 1; omega
    have hsH : s ≠ 2^(k+1) := by
      intro h; rw [h, hdvd, Nat.mul_mod_right] at hmod; omega
    -- the canonical shape of z at p + s
    have hzs : ∀ b < 2^(k+1), z (p + s) b = (decide (b < 2^v) || decide (2^(k+1) - 2^v ≤ b)) := by
      intro b hb
      by_cases hlt : s < 2^(k+1)
      · exact IH1 v hvk' s hs0 hlt hmod b hb
      · have hs' : (s - 2^(k+1)) % 2^(v+1) = 2^v := by
          have : s = (s - 2^(k+1)) + 2^(v+1) * 2^(k-v) := by rw [← hdvd]; omega
          rw [this, Nat.add_mul_mod_self_left] at hmod; exact hmod
        have := IH2 v hvk' (s - 2^(k+1)) (by omega) (by omega) hs' b hb
        rwa [show p + 2^(k+1) + ((s - 2^(k+1) : ℕ) : ℤ) = p + s by
          rw [ez1]; push_cast [Nat.cast_sub (show 2^(k+1) ≤ s by omega)]; ring] at this
    -- lift back to x
    by_cases ha1 : a < 2^k
    · have := hzs a (by omega)
      rw [hzval, if_pos ha1] at this
      rw [this]
      have hA : ¬ (2^(k+1) - 2^v ≤ a) := by omega
      have hB : ¬ (2^(k+2) - 2^v ≤ a) := by omega
      rw [decide_eq_false hA, decide_eq_false hB]
    by_cases ha2 : a < 3 * 2^k
    · rw [cycle_power_dyadic_full_triple_middle_free k x htight hexact p h0 hmid h1 s hs0 hs hsH a (by omega) ha2]
      have hA : ¬ (a < 2^v) := by omega
      have hB : ¬ (2^(k+2) - 2^v ≤ a) := by omega
      rw [decide_eq_false hA, decide_eq_false hB]; rfl
    · have := hzs (a - 2^(k+1)) (by omega)
      rw [hzval, if_neg (by omega), show a - 2^(k+1) + 2^(k+2) - 2^(k+1) = a by omega] at this
      rw [this]
      have hA : ¬ (a - 2^(k+1) < 2^v) := by omega
      have hB : ¬ (a < 2^v) := by omega
      rw [decide_eq_false hA, decide_eq_false hB, Bool.false_or, Bool.false_or]
      by_cases hc : 2^(k+2) - 2^v ≤ a
      · have hC : 2^(k+1) - 2^v ≤ a - 2^(k+1) := by omega
        rw [decide_eq_true hc, decide_eq_true hC]
      · have hC : ¬ (2^(k+1) - 2^v ≤ a - 2^(k+1)) := by omega
        rw [decide_eq_false hc, decide_eq_false hC]
