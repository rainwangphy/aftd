import AFTD.Prelude

/-!
# ordinal_ef1_canonical_round_word_valid

Topic: fair_division   Node: 0f3fe22ca783

Provenance: helper lemma. arXiv:2209.03286

For any positive number of agents n and any number of goods m, assigning each good at rank i to agent i mod n yields an ordinal EF1 round word where no two goods in the same quotient block of size n share an owner.
-/

/-- Canonical round-robin allocation is a valid ordinal EF1 round word. -/
theorem ordinal_ef1_canonical_round_word_valid (n m : ℕ) (hn : 0 < n) :
    ∀ i j : Fin m, i.val / n = j.val / n →
      (⟨i.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨j.val % n, Nat.mod_lt _ hn⟩ → i = j := by
  intro i j hdiv hmod
  apply Fin.ext
  have hmod' : i.val % n = j.val % n := Fin.mk.inj hmod
  rw [← Nat.div_add_mod i.val n, hdiv, hmod', Nat.div_add_mod]
