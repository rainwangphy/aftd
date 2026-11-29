import AFTD.Prelude

/-!
# Op1385StateWalk

Topic: automata   Node: ca8320ed19b5

Provenance: helper lemma. State projections for arXiv:2611.10136, Conjecture 19. The equal-word double-cycle obstruction is the EDA condition in General Algorithms for Testing the Ambiguity of Finite Automata, https://cs.nyu.edu/~mohri/pub/amb.pdf.

A walk of a fixed binary-labeled state graph records its sequence of public directions and successor states.
-/

inductive Op1385StateWalk {Q : Type} (T : Q → Bool → Q → Prop) (p : Q) :
    List (Bool × Q) → Q → Prop where
  | root : Op1385StateWalk T p [] p
  | step {xs q} (h : Op1385StateWalk T p xs q) (b : Bool) (r : Q) (he : T q b r) :
      Op1385StateWalk T p (xs ++ [(b,r)]) r
