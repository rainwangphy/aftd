import AFTD.Prelude

/-!
# RwCakeProtocol

Topic: fair_division   Node: aa02bb359b40

Provenance: formalization of a published result. Source: Robertson-Webb query model as in A Deterministic Polynomial-Query Protocol for Envy-Free Cake Cutting, arXiv:2611.30002, and Aziz and Mackenzie, arXiv:1604.03655

A deterministic protocol for n agents in the Robertson-Webb model is a decision tree. A leaf consists of a natural number k, an infinite sequence t : ℕ → ℝ of real numbers, of which only the terms t(0), ..., t(k) are used, as the endpoints of k consecutive pieces of the cake, and a function giving the agent who owns each of the k pieces. An Eval node asks agent i for the value of the interval from x to y and continues according to the real answer. A Cut node asks agent i for a point y for which the interval from x to y has value a, and continues according to the answer, which is none if there is no such point.
-/

inductive RwCakeProtocol (n : ℕ)
  | leaf (k : ℕ) (t : ℕ → ℝ) (owner : Fin k → Fin n)
  | eval (i : Fin n) (x y : ℝ) (next : ℝ → RwCakeProtocol n)
  | cut (i : Fin n) (x a : ℝ) (next : Option ℝ → RwCakeProtocol n)
