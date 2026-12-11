import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_missing_half_offset_pair_false

Topic: combinatorics   Node: fc1ecb7ae37e

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-11); no claim about the open problem itself.

Let Q = 2^(j+1), D = 4Q = 2^(j+3), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p does not contain the half offset 2Q = D/2 but contains the offsets Q, 2Q - 1 and 3Q - 1, and the class rooted at p - 2Q contains the offsets Q and 3Q - 1. Then a contradiction follows (False). In particular two classes that are full except for the offset D/2 cannot be rooted D/2 apart.
-/

theorem cycle_power_dyadic_missing_half_offset_pair_false (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ)
    (h0 : x p (2*2^(j+1)) = false) (hq : x p (2^(j+1)) = true)
    (hh : x p (2*2^(j+1) - 1) = true) (h3 : x p (3*2^(j+1) - 1) = true)
    (gq : x (p - ((2*2^(j+1) : ℕ) : ℤ)) (2^(j+1)) = true)
    (g3 : x (p - ((2*2^(j+1) : ℕ) : ℤ)) (3*2^(j+1) - 1) = true) : False := by
  have e2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have e3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have hpos : 2 ≤ 2^(j+1) := by
    have h1 : 0 < 2^j := by positivity
    have h2 : (2:ℕ)^(j+1) = 2*2^j := by ring
    omega
  have hj0 : 0 < 2^j := by positivity
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = 2^(j+1) := ⟨_, rfl⟩
  rw [← hQ] at h0 hq hh h3 gq g3 e2 e3 hpos
  obtain ⟨L, hL⟩ : ∃ L : ℤ, L = p - ((2*Q : ℕ) : ℤ) := ⟨_, rfl⟩
  rw [← hL] at gq g3
  have hp2 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+2) →
      (b < 2^(j+1) → x r (b + 2^(j+3) - 2^(j+2)) = true → x r b = true) ∧
      (2^(j+1) ≤ b → x r b = true → x r (b + 2^(j+3) - 2^(j+2)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+3) (j+2) (by omega) (by omega) (x r) (htight r) b h
  have hp1 : ∀ (r : ℤ) (b : ℕ), b < 2^(j+1) →
      (b < 2^j → x r (b + 2^(j+3) - 2^(j+1)) = true → x r b = true) ∧
      (2^j ≤ b → x r b = true → x r (b + 2^(j+3) - 2^(j+1)) = true) := fun r b h =>
    cycle_power_dyadic_tight_class_parent (j+3) (j+1) (by omega) (by omega) (x r) (htight r) b h
  have Pup : ∀ (r : ℤ) (b : ℕ), Q ≤ b → b < 2*Q → x r b = true → x r (b + 2*Q) = true := by
    intro r b hb1 hb2 hx
    have := (hp2 r b (by omega)).2 (by omega) hx
    rwa [show b + 2^(j+3) - 2^(j+2) = b + 2*Q by omega] at this
  have Pdn : ∀ (r : ℤ) (b : ℕ), b < Q → x r (b + 2*Q) = true → x r b = true := by
    intro r b hb hx
    exact (hp2 r b (by omega)).1 (by omega) (by rwa [show b + 2^(j+3) - 2^(j+2) = b + 2*Q by omega])
  have Zero : ∀ r : ℤ, x r (3*Q) = true → x r 0 = true := by
    intro r hx
    exact (hp1 r 0 (by omega)).1 hj0 (by rwa [show 0 + 2^(j+3) - 2^(j+1) = 3*Q by omega])
  have p3q : x p (3*Q) = true := by
    have := Pup p Q (le_refl _) (by omega) hq
    rwa [show Q + 2*Q = 3*Q by omega] at this
  have pq1 : x p (Q-1) = true := Pdn p (Q-1) (by omega) (by rwa [show Q - 1 + 2*Q = 3*Q - 1 by omega])
  have pD : x p (4*Q-1) = true := by
    have := Pup p (2*Q-1) (by omega) (by omega) hh
    rwa [show 2*Q - 1 + 2*Q = 4*Q - 1 by omega] at this
  have l3q : x L (3*Q) = true := by
    have := Pup L Q (le_refl _) (by omega) gq
    rwa [show Q + 2*Q = 3*Q by omega] at this
  have lq1 : x L (Q-1) = true := Pdn L (Q-1) (by omega) (by rwa [show Q - 1 + 2*Q = 3*Q - 1 by omega])
  -- step 1: the pair (p+Q-1, p+2Q) is covered by a class S rooted in (p, p+Q), which then owns the
  -- rank-(j+2) pair at p+2Q
  have step1 : ∃ (a : ℕ) (S : ℤ), a + 1 < Q ∧ S = p + (Q:ℤ) - 1 - (a:ℤ) ∧
      x S (a + Q + 1) = true ∧ x S (a + 3*Q + 1) = true := by
    obtain ⟨a, ha, hx1, hx2⟩ := hcover (Q+1) (by omega) (by omega) (p + (Q:ℤ) - 1)
    obtain ⟨S, hS⟩ : ∃ S : ℤ, S = p + (Q:ℤ) - 1 - (a:ℤ) := ⟨_, rfl⟩
    rw [← hS] at hx1 hx2
    by_cases c1 : a + 1 < Q
    · refine ⟨a, S, c1, hS, by rwa [show a + (Q+1) = a + Q + 1 by omega] at hx2, ?_⟩
      have := Pup S (a + (Q+1)) (by omega) (by omega) hx2
      rwa [show a + (Q+1) + 2*Q = a + 3*Q + 1 by omega] at this
    exfalso
    by_cases c2 : a + 1 = Q
    · have hSp : S = p := by omega
      rw [hSp, show a + (Q+1) = 2*Q by omega, h0] at hx2
      exact absurd hx2 (by simp)
    by_cases c3 : a < 2*Q
    · have u := Pup S a (by omega) c3 hx1
      have := rt1h_own (j+3) x hexact (j+2) (by omega) S p a (a + 2*Q) (Q-1) (3*Q-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hx1 u pq1 h3
      omega
    · have u := Pdn S (a - 2*Q) (by omega) (by rwa [show a - 2*Q + 2*Q = a by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) S L (a - 2*Q) a (Q-1) (3*Q-1)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hx1 lq1 g3
      omega
  obtain ⟨a, S, ha1, hS, hw, hw2⟩ := step1
  -- step 2: the pair (p+Q, p+2Q) is covered by the same class, so S contains the vertex p+Q
  have s2 : x S (a+1) = true := by
    obtain ⟨b, hb, hy1, hy2⟩ := hcover Q (by omega) (by omega) (p + (Q:ℤ))
    obtain ⟨T, hT⟩ : ∃ T : ℤ, T = p + (Q:ℤ) - (b:ℤ) := ⟨_, rfl⟩
    rw [← hT] at hy1 hy2
    by_cases c1 : b < Q
    · have u := Pup T (b + Q) (by omega) (by omega) hy2
      have hTS := rt1h_own (j+3) x hexact (j+2) (by omega) T S (b + Q) (b + Q + 2*Q) (a + Q + 1) (a + 3*Q + 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hy2 u hw hw2
      have hb' : b = a + 1 := by omega
      rw [hTS, hb'] at hy1
      exact hy1
    exfalso
    by_cases c2 : b = Q
    · have hTp : T = p := by omega
      rw [hTp, c2, show Q + Q = 2*Q by omega, h0] at hy2
      exact absurd hy2 (by simp)
    by_cases c3 : b < 2*Q
    · have u := Pup T b (by omega) c3 hy1
      have := rt1h_own (j+3) x hexact (j+2) (by omega) T p b (b + 2*Q) Q (3*Q)
        (by omega) (by omega) (by omega) (by omega) (by omega) hy1 u hq p3q
      omega
    · have u := Pdn T (b - 2*Q) (by omega) (by rwa [show b - 2*Q + 2*Q = b by omega])
      have := rt1h_own (j+3) x hexact (j+2) (by omega) T L (b - 2*Q) b Q (3*Q)
        (by omega) (by omega) (by omega) (by omega) (by omega) u hy1 gq l3q
      omega
  -- step 3: the pair (p+2Q-1, p+4Q) has no coverer
  obtain ⟨c, hc, hz1, hz2⟩ := hcover (2*Q+1) (by omega) (by omega) (p + ((2*Q : ℕ) : ℤ) - 1)
  obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2*Q : ℕ) : ℤ) - 1 - (c:ℤ) := ⟨_, rfl⟩
  rw [← hU] at hz1 hz2
  by_cases c1 : Q ≤ c
  · have u := Pup U c c1 (by omega) hz1
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U p c (c + 2*Q) (2*Q-1) (4*Q-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) hz1 u hh pD
    omega
  by_cases c2 : c + 1 = Q
  · have z3 : x U (3*Q) = true := by rwa [show c + (2*Q+1) = 3*Q by omega] at hz2
    have z0 := Zero U z3
    have := rt1h_own (j+3) x hexact (j+1) (by omega) U S 0 (3*Q) (a+1) (a + 3*Q + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) z0 z3 s2 hw2
    omega
  · have u := Pdn U (c + 1) (by omega) (by rwa [show c + 1 + 2*Q = c + (2*Q+1) by omega])
    have := rt1h_own (j+3) x hexact (j+2) (by omega) U S (c+1) (c + (2*Q+1)) (a + Q + 1) (a + 3*Q + 1)
      (by omega) (by omega) (by omega) (by omega) (by omega) u hz2 hw hw2
    omega
