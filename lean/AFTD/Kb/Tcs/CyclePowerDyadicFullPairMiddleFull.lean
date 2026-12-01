import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicExactEndpoints
import AFTD.Kb.Tcs.CyclePowerDyadicFullPairMiddleUpperQuarter
import AFTD.Kb.Tcs.CyclePowerRootedReflect
import AFTD.Kb.Tcs.CyclePowerRootedReflectExact
import AFTD.Kb.Tcs.CyclePowerRootedReflectCover
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeightReflect

/-!
# cycle_power_dyadic_full_pair_middle_full

Topic: combinatorics   Node: 851565724146

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer equivalence covers of the cycle power induce. Proved here (RT-1, 2026-12-01); no claim about the open problem itself.

Let m >= 2. In a tight (class weight = size, i.e. parent-closed in the dyadic tree), exactly dyadically covered (every pair at distance 2^m - 2^i, i < m, lies in exactly one class) and fully covered (every pair at distance 1..2^m-1 lies in some class) integer Boolean class model x at exponent m (x r a says the class rooted at r contains offset a, 0 <= a < 2^m); no vertex-count hypothesis, if the classes rooted at p and p + 2^m are full, then the class rooted at p + 2^(m-1) is full as well.
-/

theorem cycle_power_dyadic_full_pair_middle_full (m : ℕ) (hm : 2 ≤ m) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (h0 : ∀ a < 2^m, x p a = true) (h1 : ∀ a < 2^m, x (p + 2^m) a = true) :
    ∀ a < 2^m, x (p + 2^(m-1)) a = true := by
  have hH : (2:ℕ)^m = 2 * 2^(m-1) := by rw [← pow_succ']; congr 1; omega
  have hQ : (2:ℕ)^(m-1) = 2 * 2^(m-2) := by rw [← pow_succ']; congr 1; omega
  have hHi : ((2:ℤ))^m = 2 * (2:ℤ)^(m-1) := by rw [← pow_succ']; congr 1; omega
  have hD1 : 1 ≤ 2^m := Nat.one_le_two_pow
  -- upper middle quarter
  have hup := (cycle_power_dyadic_full_pair_middle_upper_quarter m hm x htight hexact hcover p h0 h1).2
  -- lower middle quarter, by reflection
  set D := 2^m with hD
  let y := cycle_power_rooted_reflect D x
  have hy : ∀ q a, y q a = x (-q-((D-1 : ℕ) : ℤ)) (D-1-a) := fun _ _ => rfl
  have htight' : ∀ q, cycle_power_dyadic_class_weight m (y q) =
      (Finset.range (2^m)).sum (fun a => (y q a).toNat) := by
    intro q
    have e : y q = fun a => x (-q-((D-1 : ℕ) : ℤ)) (2^m-1-a) := rfl
    rw [e, cycle_power_dyadic_class_weight_reflect, htight]
    rw [← Finset.sum_range_reflect]
  have hexact' : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (y (v-(a : ℤ)) a && y (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1 := by
    intro i hi
    exact cycle_power_rooted_reflect_exact D (2^i) (by positivity)
      (Nat.pow_le_pow_right (by norm_num) hi.le) x (hexact i hi)
  have hcover' := cycle_power_rooted_reflect_cover D (by positivity) x hcover
  set p' : ℤ := -(p + 2^m) - ((D-1 : ℕ) : ℤ) with hp'
  have h0' : ∀ a < 2^m, y p' a = true := by
    intro a ha; rw [hy]
    rw [show -p' - ((D-1 : ℕ) : ℤ) = p + 2^m by rw [hp']; ring]
    exact h1 _ (by omega)
  have h1' : ∀ a < 2^m, y (p' + 2^m) a = true := by
    intro a ha; rw [hy]
    rw [show -(p' + 2^m) - ((D-1 : ℕ) : ℤ) = p by rw [hp']; ring]
    exact h0 _ (by omega)
  have hlow := (cycle_power_dyadic_full_pair_middle_upper_quarter m hm y htight' hexact' hcover' p' h0' h1').2
  have hmidroot : -(p' + 2^(m-1)) - ((D-1 : ℕ) : ℤ) = p + 2^(m-1) := by
    rw [hp', hD, hHi]; ring
  -- all middle offsets
  have hmid : ∀ c0, 2^(m-2) ≤ c0 → c0 < 3 * 2^(m-2) → x (p + 2^(m-1)) c0 = true := by
    intro c0 hc1 hc2
    by_cases hcH : 2^(m-1) ≤ c0
    · have := hup (c0 - (2^(m-1) - 1)) (by omega) (by omega)
      rwa [show 2^(m-1) - 1 + (c0 - (2^(m-1) - 1)) = c0 by omega] at this
    · have := hlow (2^(m-1) - c0) (by omega) (by omega)
      rw [hy, hmidroot, show D - 1 - (2^(m-1) - 1 + (2^(m-1) - c0)) = c0 by omega] at this
      exact this
  -- parent closure
  have hpar := cycle_power_dyadic_tight_class_parent m (m-1) (by omega) (by omega) (x (p + 2^(m-1)))
    (htight _)
  intro a ha
  rw [show m - 1 - 1 = m - 2 by omega] at hpar
  by_cases ha1 : a < 2^(m-2)
  · exact (hpar a (by omega)).1 ha1 (hmid _ (by omega) (by omega))
  · by_cases ha2 : a < 3 * 2^(m-2)
    · exact hmid a (by omega) ha2
    · have := (hpar (a - 2^(m-1)) (by omega)).2 (by omega) (hmid _ (by omega) (by omega))
      rwa [show a - 2^(m-1) + 2^m - 2^(m-1) = a by omega] at this
