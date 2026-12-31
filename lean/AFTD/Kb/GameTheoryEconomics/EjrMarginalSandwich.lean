import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPavSatisfiesEjr
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_marginal_sandwich

Topic: social_choice   Node: 026855262a08

Provenance: helper lemma. IN-3681, OP-22. Compare the single-size PAV guarantee of arXiv:1407.8269 Theorem 10, the two adjacent sizes of arXiv:2302.01989 Proposition 8 and ejr_pav_four_window. Experiments 96415, 96427 and 96429 test the bound on every remaining harmonic increment without requiring global score maximization.

For a profile A with at least one voter and any committee W, harmonic score maximization among committees of the same size implies bounded A W. This bound, which says that each unused candidate increases harmonic score by at most n divided by one plus committee size, implies that W satisfies EJR at its size.
-/

namespace EJRGain
open Finset EJRHarm
variable {n m : ℕ}

def bounded (A : Fin n → Finset (Fin m)) (W : Finset (Fin m)) : Prop :=
  ∀ c ∉ W, score A (insert c W) ≤ score A W + (n : ℚ)/(W.card+1)

lemma best (A : Fin n → Finset (Fin m)) {W : Finset (Fin m)}
    (maxW : ∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W) : bounded A W :=
  fun c out => next_bound A maxW (insert c W) (card_insert_of_notMem out)
end EJRGain

open EJRGain EJRHarm Finset

theorem ejr_marginal_sandwich {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n)
    (W : Finset (Fin m)) :
    ((∀ U : Finset (Fin m), U.card = W.card → score A U ≤ score A W) → bounded A W) ∧
    (bounded A W → is_ejr_committee A W.card W) := by
  refine ⟨best A,fun h => ⟨rfl,?_⟩⟩
  intro r pr G co
  by_contra! bad
  obtain ⟨c,out,lt⟩ := breach A hn pr G co bad
  have p : 0 < W.card := Nat.pos_of_mul_pos_left ((Nat.mul_pos pr hn).trans_le co.1)
  have lower : (n : ℚ)/(W.card+1) < (n : ℚ)/W.card :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  exact (add_lt_add_right lower _).not_ge (lt.trans (h c out))
