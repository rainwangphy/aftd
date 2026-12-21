import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MooresNimMoves

/-!
# moores_nim_wf

Topic: combinatorial_games   Node: 1c14bd6b894d

Provenance: helper lemma. arXiv:2612.25516 Section 4

The move relation of Moore's Nim on n piles with bound k is well-founded because every legal move strictly reduces the sum of tokens.
-/

/-- The move relation of Moore's Nim is well-founded. -/
theorem moores_nim_wf (n k : ℕ) :
    WellFounded (fun (y x : Fin n → ℕ) => moores_nim_moves n k x y) := by
  let f : (Fin n → ℕ) → ℕ := fun x => ∑ i, x i
  have hf : ∀ y x, moores_nim_moves n k x y → f y < f x := by
    intro y x h
    rcases h with ⟨hle, hcard, _⟩
    have hpos : 0 < (Finset.univ.filter (fun i => y i < x i)).card := by omega
    have hn : (Finset.univ.filter (fun i => y i < x i)).Nonempty := Finset.card_pos.mp hpos
    obtain ⟨i, hi⟩ := hn
    have hi_lt : y i < x i := (Finset.mem_filter.mp hi).2
    exact Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi_lt⟩
  exact WellFounded.mono (measure f).wf (fun y x h => hf y x h)
