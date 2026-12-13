import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corner_descends_to_right_neighbour

Topic: combinatorics   Node: 532ef0502eac

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-13); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight m of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let i + 1 < m. Suppose the class rooted at s contains the offset 2^(i+1) - 1 and the class rooted at s + 2^i contains the offset 2^i (the vertex s + 2^(i+1)). Then the class rooted at s + 2^i contains the offset 2^i - 1.
-/

theorem cycle_power_dyadic_corner_descends_to_right_neighbour (m i : ℕ) (hi : i + 1 < m)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (s : ℤ) (hS : x s (2^(i+1) - 1) = true)
    (hQ : x (s + ((2^i : ℕ) : ℤ)) (2^i) = true) :
    x (s + ((2^i : ℕ) : ℤ)) (2^i - 1) = true := by
  have e1 : (2:ℕ)^(i+1) = 2*2^i := by ring
  have hE0 : 0 < 2^i := by positivity
  have hDm : 4 * 2^i ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (show i + 2 ≤ m by omega)
    rw [show (2:ℕ)^(i+2) = 4*2^i by ring] at this
    exact this
  have hlast : ∀ u : ℤ, x u (2^m - 1) = true := by
    intro u
    have h := hexact 0 (by omega) u
    simp at h
    exact h.2
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(i+1) →
      (b < 2^i → x q (b + 2^m - 2^(i+1)) = true → x q b = true) ∧
      (2^i ≤ b → x q b = true → x q (b + 2^m - 2^(i+1)) = true) := fun q b h =>
    cycle_power_dyadic_tight_class_parent m (i+1) (by omega) (by omega) (x q) (htight q) b h
  have hown := rt1h_own m x hexact (i+1) (by omega)
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
  obtain ⟨Dm, hDd⟩ : ∃ Dm : ℕ, Dm = 2^m := ⟨_, rfl⟩
  rw [← hE] at e1 hE0 hQ hDm ⊢
  rw [e1] at hp1 hown hS
  rw [← hE] at hp1
  rw [← hDd] at hp1 hown hlast hDm
  obtain ⟨Q, hQd⟩ : ∃ Q : ℤ, Q = s + (E : ℤ) := ⟨_, rfl⟩
  rw [← hQd] at hQ ⊢
  have hQ7 : x Q (E + Dm - 2*E) = true := (hp1 Q E (by omega)).2 le_rfl hQ
  obtain ⟨a, ha, hu1, hu2⟩ := hcover (2^m - 2*E + 1) (by omega) (by omega) (s + ((2*E : ℕ) : ℤ) - 1)
  rw [← hDd] at ha hu2
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = s + ((2*E : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : E ≤ a
  · exfalso
    have u := (hp1 U a (by omega)).2 c1 hu1
    have := hown U s a (a + Dm - 2*E) (2*E - 1) (Dm - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hu1 u hS (hlast s)
    omega
  by_cases c2 : a + 1 < E
  · exfalso
    have u := (hp1 U (a + 1) (by omega)).1 (by omega)
      (by rwa [show a + 1 + Dm - 2*E = a + (Dm - 2*E + 1) by omega])
    have := hown U Q (a + 1) (a + (Dm - 2*E + 1)) E (E + Dm - 2*E)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hu2 hQ hQ7
    omega
  · have hUQ : U = Q := by omega
    rw [← hUQ]
    rwa [show E - 1 = a by omega]
