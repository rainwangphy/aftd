import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerDyadicFullClassTopRankOwner
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cycle_power_dyadic_full_triple_middle_free

Topic: combinatorics   Node: aeef7fe79c11

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer equivalence covers of the cycle power induce. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Let D = 2^(k+2), H = 2^(k+1). In a tight (class weight = size, i.e. parent-closed in the dyadic tree), exactly dyadically covered (every pair at distance 2^m - 2^i, i < m, lies in exactly one class) and fully covered (every pair at distance 1..2^m-1 lies in some class) integer Boolean class model x at exponent k+2 (x r a says the class rooted at r contains offset a, 0 <= a < 2^m); no vertex-count hypothesis, if the classes rooted at p, p + H and p + D are full, then for every 0 < s < D with s != H the class rooted at p + s contains no offset in the middle half [2^k, 3*2^k).
-/

theorem cycle_power_dyadic_full_triple_middle_free (k : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (k+2) (x p) =
      (Finset.range (2^(k+2))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < k+2, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(k+2)-2^i)).toNat) = 1)
    (p : ℤ) (h0 : ∀ a < 2^(k+2), x p a = true) (hH : ∀ a < 2^(k+2), x (p + 2^(k+1)) a = true)
    (h1 : ∀ a < 2^(k+2), x (p + 2^(k+2)) a = true)
    (s : ℕ) (hs0 : 0 < s) (hsD : s < 2^(k+2)) (hsH : s ≠ 2^(k+1))
    (a : ℕ) (ha1 : 2^k ≤ a) (ha2 : a < 3 * 2^k) : x (p + s) a = false := by
  have e1 : (2:ℕ)^(k+1) = 2 * 2^k := by ring
  have e2 : (2:ℕ)^(k+2) = 4 * 2^k := by ring
  have ez1 : ((2:ℤ))^(k+1) = ((2^(k+1) : ℕ) : ℤ) := by push_cast; rfl
  have ez2 : ((2:ℤ))^(k+2) = ((2^(k+2) : ℕ) : ℤ) := by push_cast; rfl
  have hpar := cycle_power_dyadic_tight_class_parent (k+2) (k+1) (by omega) (by omega) (x (p + s))
    (htight _)
  simp only [Nat.add_sub_cancel] at hpar
  by_contra hx
  rw [Bool.not_eq_false] at hx
  -- the class at p + s owns a top-rank pair (b, b + H) with left end p + s + b
  obtain ⟨b, hb, hb0, hb1, hsb⟩ : ∃ b, b < 2^(k+1) ∧ x (p + s) b = true ∧
      x (p + s) (b + 2^(k+2) - 2^(k+1)) = true ∧ b ≤ a ∧ a ≤ b + 2^(k+1) := by
    by_cases haH : a < 2^(k+1)
    · exact ⟨a, haH, hx, (hpar a haH).2 ha1 hx, le_rfl, by omega⟩
    · refine ⟨a - 2^(k+1), by omega, (hpar (a - 2^(k+1)) (by omega)).1 (by omega) ?_, ?_, by omega, by omega⟩
      · rwa [show a - 2^(k+1) + 2^(k+2) - 2^(k+1) = a by omega]
      · rwa [show a - 2^(k+1) + 2^(k+2) - 2^(k+1) = a by omega]
  have hb' : 0 < s + b := by omega
  -- the left end lies in [p, p + D + H): owned by p, p + H or p + D
  by_cases c1 : s + b < 2^(k+1)
  · have := cycle_power_dyadic_full_class_top_rank_owner k x hexact (p + s) p b (s + b) hb c1 hb0 hb1 h0 (by push_cast; ring)
    omega
  by_cases c2 : s + b < 2^(k+2)
  · have := cycle_power_dyadic_full_class_top_rank_owner k x hexact (p + s) (p + 2^(k+1)) b (s + b - 2^(k+1)) hb (by omega) hb0 hb1 hH
      (by rw [ez1]; push_cast [Nat.cast_sub (show 2^(k+1) ≤ s + b by omega)]; ring)
    have : (s:ℤ) = ((2^(k+1) : ℕ) : ℤ) := by rw [← ez1]; linarith
    exact hsH (by exact_mod_cast this)
  · have := cycle_power_dyadic_full_class_top_rank_owner k x hexact (p + s) (p + 2^(k+2)) b (s + b - 2^(k+2)) hb (by omega) hb0 hb1 h1
      (by rw [ez2]; push_cast [Nat.cast_sub (show 2^(k+2) ≤ s + b by omega)]; ring)
    have : (s:ℤ) = ((2^(k+2) : ℕ) : ℤ) := by rw [← ez2]; linarith
    have : s = 2^(k+2) := by exact_mod_cast this
    omega
