import AFTD.Prelude

/-!
# is_winning_triple_in_menu

Topic: social_choice   Node: dc9a28e52823

Provenance: helper lemma. step towards condorcet_winning_triples_outcast_on_every_agenda

For a profile P and a candidate menu A, a subset S ⊆ A is a winning subset in the menu A if S has cardinality min(3, |A|) and every candidate a in A \ S is ranked above every member of S by strictly fewer than n/2 voters (2 * |{v : ∀ b ∈ S, P v a < P v b}| < n). This is exactly the per-menu clause of is_outcast_condorcet_choice.
-/

/-- Per-menu condition of is_outcast_condorcet_choice: S ⊆ A, |S| = min 3 |A|, and every outsider in A is ranked above all of S by a strict minority. -/
def is_winning_triple_in_menu {n m : ℕ} (P : Fin n → Equiv.Perm (Fin m))
    (A S : Finset (Fin m)) : Prop := S ⊆ A ∧ S.card = min 3 A.card ∧
    ∀ a ∈ A \ S, 2 * (Finset.univ.filter fun v => ∀ b ∈ S, P v a < P v b).card < n
