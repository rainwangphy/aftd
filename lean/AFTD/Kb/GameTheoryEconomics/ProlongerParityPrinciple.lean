import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsPartialDirectedTerrace
import AFTD.Kb.GameTheoryEconomics.MaxPartialDirectedTerraceLength
import AFTD.Kb.GameTheoryEconomics.IsSequenceable

/-!
# prolonger_parity_principle

Topic: combinatorial_games   Node: 2ffa90da5641

Provenance: formalization of a published result. Source: arXiv:2612.15582 Proposition 1

In the impartial directed terrace game on a finite group G of order at least 2 under normal play convention, every play of maximal length L(G) has no legal extension, and the player who wins every such maximal-length play is White if and only if L(G) is odd. If G is sequenceable, then L(G) = |G| - 1, so the player who wins every maximal-length play is White if and only if |G| is even.
-/

/-- Prolonger-parity principle: every maximal-length play of the terrace game is terminal and won by White if and only if L(G) is odd, which for sequenceable groups is equivalent to even group order. -/
theorem prolonger_parity_principle (G : Type*) [Group G] [Fintype G]
    (hn : 2 ≤ Fintype.card G) :
    let max_len : ℕ := max_partial_directed_terrace_length G
    (∀ s : List G, is_partial_directed_terrace s → s.length - 1 = max_len →
      (¬ ∃ x : G, is_partial_directed_terrace (s ++ [x])) ∧
      (Odd (s.length - 1) ↔ Odd max_len)) ∧
    (is_sequenceable G →
      max_len = Fintype.card G - 1 ∧
      (Odd max_len ↔ Even (Fintype.card G))) := by
  intro max_len
  have hbdd : BddAbove { k : ℕ | ∃ t : List G, is_partial_directed_terrace t ∧ t.length - 1 = k } := by
    use Fintype.card G
    rintro k ⟨t, ht, rfl⟩
    exact le_trans (Nat.sub_le _ _) ht.2.1.length_le_card
  refine ⟨?_, ?_⟩
  · intro s hs h_len
    refine ⟨?_, by rw [h_len]⟩
    intro ⟨x, hx⟩
    have hmem : (s ++ [x]).length - 1 ∈ { k : ℕ | ∃ t : List G, is_partial_directed_terrace t ∧ t.length - 1 = k } :=
      ⟨s ++ [x], hx, rfl⟩
    have hle : (s ++ [x]).length - 1 ≤ max_len :=
      le_csSup hbdd hmem
    have hhead : s ≠ [] := by
      rintro rfl
      simp [is_partial_directed_terrace] at hs
    have hpos : 0 < s.length := List.length_pos_of_ne_nil hhead
    have hlen' : (s ++ [x]).length = s.length + 1 := by simp
    omega
  · intro hseq
    rcases hseq with ⟨s, hs, hslen⟩
    have hmem : Fintype.card G - 1 ∈ { k : ℕ | ∃ t : List G, is_partial_directed_terrace t ∧ t.length - 1 = k } :=
      ⟨s, hs, by rw [hslen]⟩
    have hle1 : Fintype.card G - 1 ≤ max_len :=
      le_csSup hbdd hmem
    have hle2 : max_len ≤ Fintype.card G - 1 := by
      apply csSup_le ⟨Fintype.card G - 1, hmem⟩
      rintro k ⟨t, ht, rfl⟩
      exact Nat.sub_le_sub_right ht.2.1.length_le_card 1
    have hmax_eq : max_len = Fintype.card G - 1 := le_antisymm hle2 hle1
    refine ⟨hmax_eq, ?_⟩
    rw [hmax_eq, Nat.odd_iff, Nat.even_iff]
    omega
