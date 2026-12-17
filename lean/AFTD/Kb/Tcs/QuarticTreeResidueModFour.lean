import AFTD.Prelude
import AFTD.Kb.Tcs.QuarticDeletedRootMass
import AFTD.Kb.Tcs.QuarticBinaryTransitionCongruence
import AFTD.Kb.Tcs.QuarticHamiltonPinnedWords
import AFTD.Kb.Tcs.QuarticSelfDualLineCount
import AFTD.Kb.Tcs.QuarticAlternatingZeroCount

/-!
# quartic_tree_residue_mod_four

Topic: graphs   Node: e6a2fc6577db

Provenance: original. Related work: OP-3798, proposed here from op3440_pinned_tour_parity. Compare arXiv:2304.05299 on the tree partition interpretation. Experiments 63946 and 63947 correct the graph identification in 63882. No counterexample reproduced.

For every natural n≥5, every connected simple graph G on Fin n regular of degree 4, and every vertex v, put V={u : Fin n // u ≠ v} and let D be the graph induced by G on V. Define M as the number of unordered pairs s(A,B) in Sym2 (SimpleGraph V) for which A and B are edge-disjoint trees on V with union D. Call A,B on Fin n a decomposition if they are edge-disjoint with union G and both are connected and regular of degree 2. These are undirected Hamilton cycles on the whole vertex set. Let H be the number of unordered pairs s(A,B) in Sym2 (SimpleGraph (Fin n)) admitting such a decomposition. Both counts use Nat.card of the subtype of qualifying unordered pairs, counting no orientations or starting points. Then H % 4 = (Nat.choose (n+1) 2 * M) % 4.
-/

open Finset
set_option maxHeartbeats 5200000
set_option maxRecDepth 4000

open scoped Classical in
theorem quartic_tree_residue_mod_four :
    ∀ (n : ℕ), 5 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected → G.IsRegularOfDegree 4 →
    ∀ v : Fin n,
    let V := {u : Fin n // u ≠ v}
    let D : SimpleGraph V := G.induce {u | u ≠ v}
    let M := Nat.card {p : Sym2 (SimpleGraph V) //
      ∃ A B : SimpleGraph V, p = s(A,B) ∧ Disjoint A B ∧ A ⊔ B = D ∧ A.IsTree ∧ B.IsTree}
    let pair := fun A B : SimpleGraph (Fin n) =>
      Disjoint A B ∧ A ⊔ B = G ∧ A.Connected ∧ A.IsRegularOfDegree 2 ∧
        B.Connected ∧ B.IsRegularOfDegree 2
    let H := Nat.card {p : Sym2 (SimpleGraph (Fin n)) //
      ∃ A B : SimpleGraph (Fin n), p = s(A,B) ∧ pair A B}
    H % 4 = (Nat.choose (n+1) 2 * M) % 4 := by
  classical
  intro n hn G hc reg v V D M pair H
  have hs : (Q3798Graph.star G v).Nonempty := card_pos.mp (by
    rw [Q3798Graph.card_star,reg.degree_eq];decide)
  obtain ⟨p,hp⟩ := hs
  have h : 5≤Fintype.card (Fin n) := by simpa using hn
  have eq := quartic_binary_transition_congruence (Q3798Graph.coding G reg p hc) v h
  rw [quartic_hamilton_pinned_words,quartic_deleted_root_mass G reg p hc v hp h,
    Fintype.card_fin] at eq
  have hh : H=Nat.card (Q3798Graph.unord G Q3798Graph.tour) := by
    unfold H Q3798Graph.unord
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro x
    simp only [pair,Q3798Graph.tour,and_assoc]
  rw [hh]
  have e : (Nat.card (Q3798Graph.unord G Q3798Graph.tour):ZMod 4) =
      ((Nat.choose (n+1) 2*M:ℕ):ZMod 4) := by
    rw [Nat.cast_mul]
    exact eq
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp e
