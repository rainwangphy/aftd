import AFTD.Prelude

/-!
# maker_breaker_four_clique_safe

Topic: combinatorial_games   Node: e5c5c8bb58c8

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Formalization of the rules preceding Theorem 4.3 by finite backward induction. The free edges encode all information about previous Breaker claims relevant to future play.

The backward induction predicate maker_breaker_four_clique_safe n t q M F says Breaker can keep Maker free of a four-clique through the next q Maker turns on vertices Fin n, from Maker edges M and free edges F. It requires current safety and, when q is positive, a reply to every possible free edge chosen by Maker, after which the remaining turns are safe. A reply must claim exactly t of the remaining free edges, or all of them if fewer remain. An exhausted board ends play. Edges are unordered pairs.
-/

open Finset in
def maker_breaker_four_clique_safe (n t q : ℕ) :
    Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop :=
  Nat.rec (motive := fun _ => Finset (Sym2 (Fin n)) → Finset (Sym2 (Fin n)) → Prop)
    (fun M _ => (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).CliqueFree 4)
    (fun _ next M F =>
      (SimpleGraph.fromEdgeSet (M : Set (Sym2 (Fin n)))).CliqueFree 4 ∧
      ∀ u v : Fin n, s(u,v) ∈ F →
        ∃ R : Finset (Sym2 (Fin n)), R ⊆ F.erase s(u,v) ∧
          R.card = min t (F.erase s(u,v)).card ∧
          next (insert s(u,v) M) (F.erase s(u,v) \ R))
    q
