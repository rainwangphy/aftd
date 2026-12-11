import AFTD.Prelude

/-!
# necklace_fair_bisection

Topic: fair_division   Node: 11a47a489f9a

Provenance: formalization of a published result. Source: arXiv:2612.09956 Definition 1.1

A bisection B of an open necklace c with k colours is fair if for every colour j in Fin k, exactly half of the beads of colour j are assigned true by B.
-/

/-- A bisection B of an open necklace c is fair if each colour is divided equally between the two sides. -/
def necklace_fair_bisection {n k : ℕ} (c : Fin n → Fin k) (B : Fin n → Bool) : Prop := ∀ j : Fin k,
    2 * (Finset.univ.filter (fun (i : Fin n) => c i = j ∧ B i = true)).card =
      (Finset.univ.filter (fun (i : Fin n) => c i = j)).card
