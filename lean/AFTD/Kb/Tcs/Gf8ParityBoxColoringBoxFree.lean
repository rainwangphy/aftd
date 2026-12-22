import AFTD.Prelude
import AFTD.Kb.Tcs.GridBoxFree
import AFTD.Kb.Tcs.Gf8ParityBoxColoring

/-!
# gf8_parity_box_coloring_box_free

Topic: combinatorics   Node: fe20d9b85245

Provenance: helper lemma. pharmacist lemon, Explicit Finite-Field Colourings, Parity Doubling, and Exact Extremal Thresholds for Monochromatic Boxes in Three-Dimensional Grids (v1.0.0, Dec 2026), Theorem 1.1; submitted by PharmakonLemon as rainwangphy/aftd-platform issue #3; extends the box-free cubes of arXiv:2611.19635, Section 8, Problem 1

The explicit F_8 coloring of the 16 by 16 by 18 grid has no monochromatic axis-parallel box.
-/

theorem gf8_parity_box_coloring_box_free : grid_box_free gf8_parity_box_coloring := by
  let N : ℕ := 0x9aaa6955695a56a96a595659aa656669a66596596a69a5a95995a9596999a59959aaa995a555a6aa9aa5aa569566a99655969995599aa9a6a5965656a56a566696565a6aa656566a965aaa695a6aa6655655995a99a655656aa66695965a995a6aa96596656a66a656996a59a9a56596a9955a9aa96a66956655aa999559596a59a56aa596569aa99aa59955a96595a655a99a959656696a65a9aa65956995aa9a9555965a9a6996569a6aa55966a9a6995959a96a56556a65a995959a9655aa6a9a6a56656a6a6995659a69aa65959aa6a9565566a5a656595959a9a56699a659a56566a6aaa6a65656a55aa6a9556565a6a66a55956a99966a9a6566a6965656996559a69a9aa95959595aa9a99aa56956a69a99595955aa5a956a6996659a9996a99a5555a5aa96695995a999a55696aaaa9a65596a595669aa56999a5996656966a5a6696665a6aa59556956a65a566a5aaa69559565aaa699a6aa9655696655a6659a95995a55665aa66a655666aaa596a69a5696595a699a56a96a5aaa6655665995599aa56a59a5696a999559999aaa99559a696965a569a5a596a5a96695a9559aaa99666a96655695a55a9656955a5aaa599a699999a5a996955695aa5a695555aaa666596669aaa96555a9a59a9699696a95a559a6669666a65a666966a96955a556aa9a555599a599969556aaaa5a5a6669669a65a966956969a5a5556a9aa55a659a6699599999999695695aa5a5a5a6969aaaaa5555a59a66996696955a5a6a95555aa99a66996666665666656a95a55a9a5a6969695556aaaa
  let R : ℕ → ℕ → ℕ := fun x y => (N >>> (18 * (16 * x + y))) % 262144
  let one : ℕ → Bool := fun p => p == 0 || p == 2 ^ p.log2
  have hT : ∀ (x y : Fin 16) (z : Fin 18),
      gf8_parity_box_coloring x y z = (R x.val y.val).testBit z.val := by
    decide +kernel
  have hK : ∀ (x₁ x₂ : Fin 16), x₁ < x₂ → ∀ (y₁ y₂ : Fin 16), y₁ < y₂ →
      one (((R x₁.val y₁.val &&& R x₁.val y₂.val) &&& R x₂.val y₁.val) &&& R x₂.val y₂.val) = true ∧
      one (262143 ^^^ (((R x₁.val y₁.val ||| R x₁.val y₂.val) ||| R x₂.val y₁.val) |||
        R x₂.val y₂.val)) = true := by
    decide +kernel
  have hone : ∀ p i j : ℕ, one p = true → p.testBit i = true → p.testBit j = true → i = j := by
    intro p i j h hi hj
    simp only [one, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · simp [h] at hi
    · rw [h, Nat.testBit_two_pow, decide_eq_true_eq] at hi hj
      omega
  have hfull : ∀ z : Fin 18, (262143 : ℕ).testBit z.val = true := by decide
  intro x₁ x₂ y₁ y₂ z₁ z₂ hx hy hz h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hne : z₁.val ≠ z₂.val := Nat.ne_of_lt hz
  obtain ⟨hp, hq⟩ := hK x₁ x₂ hx y₁ y₂ hy
  cases hc : gf8_parity_box_coloring x₁ y₁ z₁ <;> rw [hc] at h1 h2 h3 h4 h5 h6 h7
  · exact hne (hone _ _ _ hq
      (by simp only [Nat.testBit_xor, Nat.testBit_or, ← hT, hfull, hc, ← h1, ← h2, ← h3]; rfl)
      (by simp only [Nat.testBit_xor, Nat.testBit_or, ← hT, hfull, ← h4, ← h5, ← h6, ← h7]; rfl))
  · exact hne (hone _ _ _ hp
      (by simp only [Nat.testBit_and, ← hT, hc, ← h1, ← h2, ← h3]; rfl)
      (by simp only [Nat.testBit_and, ← hT, ← h4, ← h5, ← h6, ← h7]; rfl))
