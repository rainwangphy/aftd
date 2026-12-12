import AFTD.Prelude
import AFTD.Kb.Tcs.CyclePowerDyadicClassWeight
import AFTD.Kb.Tcs.CyclePowerDyadicTightClassParent
import AFTD.Kb.Tcs.CyclePowerExactPairUnique
import AFTD.Kb.Tcs.CyclePowerDyadicMiddleOffsetOuterEighthsFarQuarter

/-!
# cycle_power_dyadic_full_class_top_low_dyadic_chain

Topic: combinatorics   Node: c3923a907dcd

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Proved here (RT-1, 2026-12-12); no claim about the open problem itself.

Let D = 2^(j+3), H = D/2 = 2^(j+2), and let x be a tight, exactly dyadically covered, fully covered integer Boolean class model at exponent j+3 (x r a says that the class rooted at r contains offset a; tight: cycle_power_dyadic_class_weight of every class equals its size; exact: for i < j+3 and every vertex v exactly one a < 2^i has x (v-a) a and x (v-a) (a+D-2^i); covered: for 1 <= d < D and every v some a < D-d has x (v-a) a and x (v-a) (a+d); no vertex-count hypothesis). Suppose the class rooted at p is full: it contains every offset b < D. Let 1 <= r < H/2 and suppose the class rooted at p + r contains the offset H - r (the vertex p + H). Then for every i <= j+1 the class rooted at p + 2^i contains the offsets 2^i - 1 and D - 2^i (the vertices p + 2^(i+1) - 1 and p + D).
-/

theorem cycle_power_dyadic_full_class_top_low_dyadic_chain (j : ℕ) (x : ℤ → ℕ → Bool)
    (htight : ∀ p, cycle_power_dyadic_class_weight (j+3) (x p) =
      (Finset.range (2^(j+3))).sum (fun a => (x p a).toNat))
    (hexact : ∀ i < j+3, ∀ v : ℤ, (Finset.range (2^i)).sum (fun a =>
      (x (v-(a : ℤ)) a && x (v-(a : ℤ)) (a+2^(j+3)-2^i)).toNat) = 1)
    (hcover : ∀ d : ℕ, 1 ≤ d → d < 2^(j+3) → ∀ v : ℤ,
      ∃ a : ℕ, a < 2^(j+3)-d ∧ x (v-(a : ℤ)) a = true ∧ x (v-(a : ℤ)) (a+d) = true)
    (p : ℤ) (hfull : ∀ b < 2^(j+3), x p b = true)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : r < 2^(j+1))
    (hT : x (p + (r : ℤ)) (2^(j+2) - r) = true) :
    ∀ i, i ≤ j+1 → x (p + ((2^i : ℕ) : ℤ)) (2^i - 1) = true ∧
      x (p + ((2^i : ℕ) : ℤ)) (2^(j+3) - 2^i) = true := by
  have step : ∀ i, i ≤ j+1 → ∀ (W : ℤ) (b0 : ℕ), b0 < 2^(i+1) →
      W + (b0 : ℤ) = p + ((2^(i+1) : ℕ) : ℤ) → x W b0 = true →
      x W (b0 + 2^(j+3) - 2^(i+1)) = true →
      (∀ s : ℕ, 2^i < s → s < 2^(i+1) → W ≠ p + (s : ℤ)) →
      x (p + ((2^i : ℕ) : ℤ)) (2^i - 1) = true ∧
        x (p + ((2^i : ℕ) : ℤ)) (2^(j+3) - 2^i) = true := by
    intro i hi W b0 hb0 hWv hW1 hW2 hWn
    have hpar := fun (q : ℤ) (a : ℕ) (ha : a < 2^(i+1)) =>
      cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega) (x q) (htight q) a ha
    simp only [Nat.add_sub_cancel] at hpar
    obtain ⟨E, hE⟩ : ∃ E : ℕ, E = 2^i := ⟨_, rfl⟩
    have hI : 2^(i+1) = 2*E := by rw [hE]; ring
    have hE1 : 1 ≤ E := by rw [hE]; exact Nat.one_le_two_pow
    have hED : 2*E ≤ 2^(j+2) := by
      rw [← hI]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hD : (2:ℕ)^(j+3) = 2*2^(j+2) := by ring
    rw [← hE] at hpar hWn ⊢
    obtain ⟨a, ha, hu1, hu2⟩ := hcover (2^(j+3) - 2*E + 1) (by omega) (by omega)
      (p + ((2*E : ℕ) : ℤ) - 1)
    obtain ⟨U, hU⟩ : ∃ U : ℤ, U = p + ((2*E : ℕ) : ℤ) - 1 - (a : ℤ) := ⟨_, rfl⟩
    rw [← hU] at hu1 hu2
    by_cases c1 : E ≤ a
    · exfalso
      have u := (hpar U a (by omega)).2 c1 hu1
      have := rt1h_own (j+3) x hexact (i+1) (by omega) U p a (a + 2^(j+3) - 2^(i+1))
        (2*E - 1) (2^(j+3) - 1)
        (by omega) (by omega) rfl (by omega) (by omega) hu1 u
        (hfull _ (by omega)) (hfull _ (by omega))
      omega
    by_cases c2 : a + 1 < E
    · exfalso
      have u := (hpar U (a+1) (by omega)).1 (by omega)
        (by rwa [show a + 1 + 2^(j+3) - 2^(i+1) = a + (2^(j+3) - 2*E + 1) by omega])
      have hUW := rt1h_own (j+3) x hexact (i+1) (by omega) U W (a+1) (a + (2^(j+3) - 2*E + 1))
        b0 (b0 + 2^(j+3) - 2^(i+1))
        (by omega) hb0 (by omega) rfl (by rw [hWv]; omega) u hu2 hW1 hW2
      exact hWn (2*E - 1 - a) (by omega) (by omega) (by omega)
    · have hUE : U = p + ((E : ℕ) : ℤ) := by omega
      rw [← hUE]
      refine ⟨?_, ?_⟩
      · rwa [show E - 1 = a by omega]
      · rwa [show 2^(j+3) - E = a + (2^(j+3) - 2*E + 1) by omega]
  have e1 : (2:ℕ)^(j+1+1) = 2*2^(j+1) := by ring
  have e2 : (2:ℕ)^(j+2) = 2*2^(j+1) := by ring
  have e3 : (2:ℕ)^(j+3) = 4*2^(j+1) := by ring
  have main : ∀ n i, i + n = j+1 → x (p + ((2^i : ℕ) : ℤ)) (2^i - 1) = true ∧
      x (p + ((2^i : ℕ) : ℤ)) (2^(j+3) - 2^i) = true := by
    intro n
    induction n with
    | zero =>
      intro i hi
      have hij : i = j+1 := by omega
      subst hij
      have hp := cycle_power_dyadic_tight_class_parent (j+3) (j+1+1) (by omega) (by omega)
        (x (p + (r : ℤ))) (htight (p + (r : ℤ))) (2^(j+2) - r) (by omega)
      simp only [Nat.add_sub_cancel] at hp
      refine step (j+1) le_rfl (p + (r : ℤ)) (2^(j+2) - r) (by omega) (by omega) hT
        (hp.2 (by omega) hT) ?_
      intro s hs1 hs2 h
      omega
    | succ n ih =>
      intro i hi
      have IH := ih (i+1) (by omega)
      have hp := cycle_power_dyadic_tight_class_parent (j+3) (i+1) (by omega) (by omega)
        (x (p + ((2^(i+1) : ℕ) : ℤ))) (htight (p + ((2^(i+1) : ℕ) : ℤ))) 0 (by positivity)
      refine step i (by omega) (p + ((2^(i+1) : ℕ) : ℤ)) 0 (by positivity) (by simp)
        (hp.1 (by positivity) (by rw [Nat.zero_add]; exact IH.2))
        (by rw [Nat.zero_add]; exact IH.2) ?_
      intro s hs1 hs2 h
      have h' : ((2^(i+1) : ℕ) : ℤ) = (s : ℤ) := add_left_cancel h
      have h'' : (2^(i+1) : ℕ) = s := by exact_mod_cast h'
      omega
  intro i hi
  exact main (j+1-i) i (by omega)
