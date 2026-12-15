import AFTD.Prelude
import AFTD.Kb.Tcs.DiscreteIntervals

/-!
# interval_segment_class

Topic: learning   Node: dfea8b4868f6

Provenance: formalization of a published result. Source: Miit Daga and Swarna Priya Ramu, How many mistakes does it take to learn an interval? Exact Littlestone dimensions of intervals and their unions, arXiv:2611.28727, Conjecture 31 (all positions), Sections 5 and 9, equation (2) and Theorem 30 step 1. https://arxiv.org/pdf/2611.28727

For any finite list S of natural block lengths, form the finite set of Boolean functions on pairs (i,x) with i a position in S and x in Fin S[i]. Include the constantly false function. For each i also include every function in discrete_intervals S[i] extended by false outside block i. Thus equal lengths label separate blocks and lengths zero are allowed.
-/

def interval_segment_class (S : List ℕ) :
    Finset (((i : Fin S.length) × Fin S[i]) → Bool) :=
  insert (fun _ => false) (Finset.univ.biUnion fun i : Fin S.length =>
    (discrete_intervals S[i]).image fun f x =>
      if h : x.1 = i then f (h ▸ x.2) else false)
