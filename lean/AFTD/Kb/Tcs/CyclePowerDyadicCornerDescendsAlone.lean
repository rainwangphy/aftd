import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_corner_descends_alone

Topic: combinatorics   Node: 545e91de6c4f

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1); no claim about the open problem itself.

Let D = 2^m and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent m (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < m and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Let k + 3 <= m and write E = 2^k. If the class rooted at h contains the offsets 4E - 1 and D - 2E - 1, then it also contains the offsets E - 1, 2E - 1 and D - E - 1. (No hypothesis on any other class: the pair of corners at one scale gives the pair at the next scale down inside the same class.)
-/

theorem cycle_power_dyadic_corner_descends_alone (m k : ℕ) (hk : k + 3 ≤ m)
    (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight m (x p) =
      (Finset.range (2^m)).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < m, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^m-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^m → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^m-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (h : ℤ) (h1 : x h (4*2^k - 1) = true) (h2 : x h (2^m - 2*2^k - 1) = true) :
    x h (2^k - 1) = true ∧ x h (2*2^k - 1) = true ∧ x h (2^m - 2^k - 1) = true := by
  have e1 : (2:ℕ)^(k+1) = 2*2^k := by ring
  have e2 : (2:ℕ)^(k+2) = 4*2^k := by ring
  have hE0 : 0 < 2^k := by positivity
  have hDm : 8 * 2^k ≤ 2^m := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    rw [show (2:ℕ)^(k+3) = 8*2^k by ring] at this
    exact this
  have hlast : ∀ u : ℤ, x u (2^m - 1) = true := by
    intro u
    have hh := hexact 0 (by omega) u
    simp at hh
    exact hh.2
  have hp1 : ∀ (q : ℤ) (b : ℕ), b < 2^(k+1) →
      (b < 2^k → x q (b + 2^m - 2^(k+1)) = true → x q b = true) ∧
      (2^k ≤ b → x q b = true → x q (b + 2^m - 2^(k+1)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (k+1) (by omega) (by omega) (x q) (htight q) b hh
  have hp2 : ∀ (q : ℤ) (b : ℕ), b < 2^(k+2) →
      (b < 2^(k+1) → x q (b + 2^m - 2^(k+2)) = true → x q b = true) ∧
      (2^(k+1) ≤ b → x q b = true → x q (b + 2^m - 2^(k+2)) = true) := fun q b hh =>
    cycle_power_dyadic_tight_class_parent m (k+2) (by omega) (by omega) (x q) (htight q) b hh
  have hown1 := rt1h_own m x hexact (k+1) (by omega)
  have hown2 := rt1h_own m x hexact (k+2) (by omega)
  have hcov := hcover
  obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^k := ⟨_, rfl⟩
  obtain ⟨Dm, hDd⟩ : ∃ Dm : ℕ, Dm = 2^m := ⟨_, rfl⟩
  rw [← hE] at e1 e2 hE0 hDm h1 h2 ⊢
  rw [e1] at hp1 hown1
  rw [← hE] at hp1
  rw [e2, e1] at hp2
  rw [e2] at hown2
  rw [← hDd] at hp1 hp2 hown1 hown2 hDm h2 hcov hlast ⊢
  have hb1 : x h (2*E - 1) = true := (hp2 h (2*E - 1) (by omega)).1 (by omega)
    (by rwa [show 2*E - 1 + Dm - 4*E = Dm - 2*E - 1 by omega])
  suffices hD : x h (Dm - E - 1) = true from
    ⟨(hp1 h (E - 1) (by omega)).1 (by omega)
      (by rwa [show E - 1 + Dm - 2*E = Dm - E - 1 by omega]), hb1, hD⟩
  obtain ⟨a, ha, hu1, hu2⟩ := hcov (Dm - 3*E) (by omega) (by omega) (h + ((2*E : ℕ) : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = h + ((2*E : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
  rw [← hU] at hu1 hu2
  by_cases c1 : 2*E ≤ a
  · exfalso
    have v := (hp2 U a (by omega)).2 (by omega) hu1
    have := hown2 U h a (a + Dm - 4*E) (2*E - 1) (Dm - 2*E - 1)
      (by omega) (by omega) rfl (by omega) (by omega) hu1 v hb1 h2
    omega
  by_cases c2 : E ≤ a
  · have v := (hp1 U a (by omega)).2 c2 hu1
    have e := hown1 U h a (a + Dm - 2*E) (2*E - 1) (Dm - 1)
      (by omega) (by omega) rfl (by omega) (by omega) hu1 v hb1 (hlast h)
    rw [e] at hu2
    rwa [show a + (Dm - 3*E) = Dm - E - 1 by omega] at hu2
  exfalso
  have u := (hp2 U (a + E) (by omega)).1 (by omega)
    (by rwa [show a + E + Dm - 4*E = a + (Dm - 3*E) by omega])
  obtain ⟨a', ha', hv1, hv2⟩ := hcov (Dm - 3*E) (by omega) (by omega) (h + ((3*E : ℕ) : ℤ) - 1)
  obtain ⟨V, hV⟩ : ∃ V : ℤ, V = h + ((3*E : ℕ) : ℤ) - 1 - (a' : ℤ) := ⟨_, rfl⟩
  rw [← hV] at hv1 hv2
  by_cases d1 : 2*E ≤ a'
  · have v := (hp2 V a' (by omega)).2 d1 hv1
    have := hown2 V U a' (a' + Dm - 4*E) (a + E) (a + (Dm - 3*E))
      (by omega) (by omega) rfl (by omega) (by omega) hv1 v u hu2
    omega
  by_cases d2 : E ≤ a'
  · have w := (hp1 V (a' - E) (by omega)).1 (by omega)
      (by rwa [show a' - E + Dm - 2*E = a' + (Dm - 3*E) by omega])
    have := hown1 V h (a' - E) (a' + (Dm - 3*E)) (2*E - 1) (Dm - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) w hv2 hb1 (hlast h)
    omega
  · have w := (hp2 V (a' + E) (by omega)).1 (by omega)
      (by rwa [show a' + E + Dm - 4*E = a' + (Dm - 3*E) by omega])
    have := hown2 V h (a' + E) (a' + (Dm - 3*E)) (4*E - 1) (Dm - 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) w hv2 h1 (hlast h)
    omega
