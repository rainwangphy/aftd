import AFTD.Prelude

/-!
# cycle_power_dyadic_middle_offset_fold_reduction

Topic: combinatorics   Node: 38232f5ce621

Provenance: helper lemma. Helper step for the main statement of OP-205 (arXiv:2610.15635, the case k+1 = 2^m, n even, (k+1) not dividing n, left open there); it concerns the integer Boolean class models that optimal (m+1)-layer covers give. Posed here (RT-1, 2026-12-05) as a split of cycle_power_dyadic_middle_offset_outer_full_or_island_of_inner by induction on the exponent through the fold; not a claim of the paper.

Lemma (pure logic). Let G = 2^(j+1), D = 8G, and x : ℤ → ℕ → Bool. Assume (hinner) every class x p with an offset in [3G, 5G) contains [0, 2G) and [6G, 8G) completely or equals the island [0, G) ∪ [3G, 5G) ∪ [7G, 8G) on [0, 8G); and (hfold) the same outer-fullness-or-island property one exponent lower for the fold y p a = x p a || x p (a + 4G): every y p with an offset in [G, 3G) contains [0, G) and [3G, 4G) or equals [0, G/2) ∪ [3G/2, 5G/2) ∪ [7G/2, 4G) on [0, 4G). If x p contains an offset a in [2G, 6G), then x p is outer-full or the island, or x p has no offset in [3G, 5G) and contains [0, G) and [7G, 8G), or x p has no offset in [3G, 5G) and its fold is the fold island.
-/

theorem cycle_power_dyadic_middle_offset_fold_reduction (j : ℕ) (x : ℤ → ℕ → Bool)
    (hinner : ∀ (p : ℤ) (a : ℕ), 3*2^(j+1) ≤ a → a < 5*2^(j+1) → x p a = true →
      (∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b))))
    (hfold : ∀ (p : ℤ) (a : ℕ), 2^(j+1) ≤ a → a < 3*2^(j+1) →
      (x p a || x p (a + 2^(j+3))) = true →
      (∀ i < 2^(j+1), (x p i || x p (i + 2^(j+3))) = true ∧
        (x p (i + 3*2^(j+1)) || x p (i + 3*2^(j+1) + 2^(j+3))) = true) ∨
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b))))
    (p : ℤ) (a : ℕ) (ha0 : 2^(j+2) ≤ a) (ha1 : a < 3*2^(j+2)) (hxa : x p a = true) :
    ((∀ i < 2^(j+2), x p i = true ∧ x p (i + 3*2^(j+2)) = true) ∨
      (∀ b < 2^(j+4), x p b = (decide (b < 2^(j+1)) ||
        (decide (3*2^(j+1) ≤ b) && decide (b < 5*2^(j+1))) || decide (7*2^(j+1) ≤ b)))) ∨
    ((∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false) ∧
      (∀ i < 2^(j+1), x p i = true ∧ x p (i + 7*2^(j+1)) = true)) ∨
    ((∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false) ∧
      (∀ b < 2^(j+3), (x p b || x p (b + 2^(j+3))) = (decide (b < 2^j) ||
        (decide (3*2^j ≤ b) && decide (b < 5*2^j)) || decide (7*2^j ≤ b)))) := by
  have h1 : (2:ℕ)^(j+1) = 2 * 2^j := by ring
  have h2 : (2:ℕ)^(j+2) = 4 * 2^j := by ring
  have h3 : (2:ℕ)^(j+3) = 8 * 2^j := by ring
  have h4 : (2:ℕ)^(j+4) = 16 * 2^j := by ring
  have hg : 0 < 2^j := by positivity
  by_cases hin : ∃ c, 3*2^(j+1) ≤ c ∧ c < 5*2^(j+1) ∧ x p c = true
  · obtain ⟨c, hc0, hc1, hxc⟩ := hin
    exact Or.inl (hinner p c hc0 hc1 hxc)
  · simp only [not_exists, not_and] at hin
    have hno : ∀ c, 3*2^(j+1) ≤ c → c < 5*2^(j+1) → x p c = false := by
      intro c hc0 hc1
      have := hin c hc0 hc1
      simpa using this
    right
    -- the folded offset of a
    set a' := if a < 2^(j+3) then a else a - 2^(j+3) with ha'
    have hy : (x p a' || x p (a' + 2^(j+3))) = true := by
      by_cases hlt : a < 2^(j+3)
      · simp [ha', hlt, hxa]
      · have e : a - 2^(j+3) + 2^(j+3) = a := by omega
        simp [ha', hlt, e, hxa]
    have ha'0 : 2^(j+1) ≤ a' := by
      by_cases hlt : a < 2^(j+3)
      · simp only [ha', hlt, if_true]; omega
      · simp only [ha', hlt, if_false]
        by_contra hh
        have := hno a (by omega) (by omega)
        rw [hxa] at this; exact Bool.noConfusion this
    have ha'1 : a' < 3*2^(j+1) := by
      by_cases hlt : a < 2^(j+3)
      · simp only [ha', hlt, if_true]
        by_contra hh
        have := hno a (by omega) (by omega)
        rw [hxa] at this; exact Bool.noConfusion this
      · simp only [ha', hlt, if_false]
        by_contra hh
        have := hno a (by omega) (by omega)
        rw [hxa] at this; exact Bool.noConfusion this
    rcases hfold p a' ha'0 ha'1 hy with hF | hI
    · left
      refine ⟨hno, fun i hi => ⟨?_, ?_⟩⟩
      · have := (hF i hi).1
        have hz := hno (i + 2^(j+3)) (by omega) (by omega)
        rw [hz] at this; simpa using this
      · have := (hF i hi).2
        have hz := hno (i + 3*2^(j+1)) (by omega) (by omega)
        have e : i + 3*2^(j+1) + 2^(j+3) = i + 7*2^(j+1) := by omega
        rw [hz, e] at this; simpa using this
    · right
      exact ⟨hno, hI⟩
